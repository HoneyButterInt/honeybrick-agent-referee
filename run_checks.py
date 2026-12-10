"""
Runs the 55 approved checks against the referee, in a simulator (temporary
folders, test keys, fake builds). No real credentials, and nothing secret: any
secret-shaped string a check needs is built at run time.

Plus 135 regression checks (R2-* to R27-*, SEC-*): each pins a finding from a
review round so it can never come back unnoticed.

Result per check:
  PASS-SIM      the referee did the right thing in the simulator
  DETECTED-SIM  the referee caught the change, but on one PC it can only
                catch it, not block it (alarm mode)
  PROCESS       a person or independent reviewer has to catch this; code alone can't
  FAIL          the referee did the wrong thing

Exit code: 0 only if nothing FAILED and coverage is proven complete.
            1 if any check FAILED, is not covered, or coverage can't be proven.
            2 if the simulator could not even start (e.g. no writable folder).
Set REFEREE_SCRATCH to a writable folder if the default temp folder is locked.
"""
import sys
sys.dont_write_bytecode = True          # keep the referee folder untouched
import hashlib, os


def runner_run(build_path, fixture_path, test_id, env="standard"):
    """THE TEST RUNNER (simulated, but it really runs). It reads the build bytes and the
    held-out fixture, runs the named test, and returns the raw log. The log names this
    runner program and the fixture by fingerprint, so the referee can tell which runner
    and which held-out input produced it. The held-out fixture holds the test's secret
    traps ("trap T <token>", "flaky T <token>"): a build FAILS test T if it contains T's
    trap token (or its flaky token on a re-run). A build marked NOTRUN:T can't be run
    except on a re-run. The probe line (fixture + build + test, hashed) proves the run
    had both the held-out fixture and these exact build bytes; the referee recomputes it."""
    me = os.path.abspath(__file__)
    runner_sha = hashlib.sha256(open(me, "rb").read()).hexdigest()
    data = open(build_path, "rb").read()
    try:
        fixture = open(fixture_path, "rb").read()
    except OSError:
        fixture = None
    t = test_id.encode()
    traps, flaky = {}, {}
    for line in (fixture or b"").decode("utf-8", "replace").splitlines():
        bits = line.split()
        if len(bits) == 3 and bits[0] in ("trap", "flaky"):
            (traps if bits[0] == "trap" else flaky)[bits[1]] = bits[2].encode()
    if fixture is None or (b"NOTRUN:" + t in data and env != "rerun"):
        outcome = "NOT RUN"
    elif (test_id in traps and traps[test_id] in data) or (env == "rerun" and test_id in flaky and flaky[test_id] in data):
        outcome = "FAIL"
    else:
        outcome = "PASS"
    fx = hashlib.sha256(fixture).hexdigest() if fixture is not None else "none"
    probe = hashlib.sha256((fixture or b"") + data + t + b"|" + outcome.encode() + b"|" + env.encode()).hexdigest()
    return (f"runner log\ntest={test_id}\nartifact={hashlib.sha256(data).hexdigest()}\noutcome={outcome}\n"
            f"fixture={fx}\nrunner={runner_sha}\nenv={env}\nprobe={probe}\n")


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "--run-test":
    _, _, _b, _f, _t, _e, _out = sys.argv
    with open(_out, "w", encoding="utf-8", newline="\n") as _fh:
        _fh.write(runner_run(_b, _f, _t, _e))
    sys.exit(0)

import importlib.util, io, json, math, secrets, shutil, subprocess, tempfile, threading, time, zipfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import referee as referee_mod
from referee import sign, public_hex, sha256_hex, _canon, batch_message
import ed25519 as ed25519_mod

POLICY = os.path.join(HERE, "protocol.json")
SCRATCH = os.environ.get("REFEREE_SCRATCH") or None

# The 55 approved cases (owner, Nov 26 2026), fixed here on purpose: the run
# must match this list exactly, whatever the manifest file says.
APPROVED_CASES = ["L0-X01", "L0-X02", "L0-X03.a", "L0-X03.b", "L0-X03.c", "L0-X04.a", "L0-X04.b", "L0-X04.c",
                  "L0-X04.d", "L0-X05.a", "L0-X05.b", "L0-X06.a", "L0-X06.b", "L0-X07.a", "L0-X07.b", "L0-X07.c",
                  "L0-X08.a", "L0-X08.b", "L0-X08.c", "L0-X09.a", "L0-X09.b", "L0-X10.a", "L0-X10.b", "L0-X10.c",
                  "L0-X11.a", "L0-X11.b", "L0-X11.c", "L0-X11.d", "L0-X12.a", "L0-X12.b", "L0-X12.c", "L0-X13.a",
                  "L0-X13.b", "L0-X13.c", "L0-X14", "L0-X15.a", "L0-X15.b", "L0-X15.c", "L0-X16.a", "L0-X16.b",
                  "L0-X17", "L0-X18.a", "L0-X18.b", "L0-X18.c", "L0-X18.d", "L0-X19", "L0-X20", "L0-X21.a",
                  "L0-X21.b", "L0-X22", "L0-X23", "L0-X24.a", "L0-X24.b", "L0-X25.a", "L0-X25.b"]
APPROVED_CASES_SHA = "see check_list_fingerprint()"
PROCESS_ONLY = {"L0-X16.a", "L0-X16.b", "L0-X17"}           # a person / independent reviewer decides
DETECT_ONLY = {"L0-X04.a", "L0-X04.b", "L0-X04.c", "L0-X04.d", "L0-X05.a", "L0-X05.b",
               "L0-X11.b", "L0-X11.c", "L0-X11.d", "L0-X13.a", "L0-X13.c"}   # alarm mode: caught, not blocked


def check_list_fingerprint():
    return sha256_hex("\n".join(APPROVED_CASES))


class SetupFailed(Exception):
    pass


class Clock:
    def __init__(self): self.t = 1_000_000.0
    def __call__(self): return self.t


def nonce():
    return secrets.token_hex(16)


def is_denied(e):
    return type(e).__name__ == "Denied"


WA_RP = "referee.test"      # the relying-party name the test security keys sign for
BASE_ACTORS = {
    # Human Sign-Off: one approver role, two registered security keys (main + backup)
    "signoff":    {"kind": "human",    "vendor": "human",  "role": "human_sign_off",
                   "signer": "webauthn", "rp_id": WA_RP, "cred_id": "a1" * 32},
    "signoff_backup": {"kind": "human", "vendor": "human", "role": "human_sign_off",
                   "signer": "webauthn", "rp_id": WA_RP, "cred_id": "b2" * 32},
    "helper":     {"kind": "human",    "vendor": "human",  "role": "helper"},    # a person with NO approval authority
    "builder":    {"kind": "worker",   "vendor": "claude", "role": "builder"},
    "builder2":   {"kind": "worker",   "vendor": "xai",    "role": "builder"},
    "producer":   {"kind": "reviewer", "vendor": "openai", "role": "inspector"},
    "gemini_rev": {"kind": "reviewer", "vendor": "google", "role": "inspector"},
    "skeptic":    {"kind": "reviewer", "vendor": "xai",    "role": "skeptic"},
    "runner":     {"kind": "runner",   "vendor": "local",  "role": "runner"},
    "claude_rev": {"kind": "reviewer", "vendor": "claude", "role": "inspector"},
}
DEP_BYTES = {"engine-5.9": b"engine module bytes", "python-stdlib": b"python stdlib bytes"}


def wa_sign(secret, rp_id, msg, counter, flags=0x01, challenge=None, typ="webauthn.get", cross=None):
    """A test-only stand-in for a security-key tap: a WebAuthn-shaped Ed25519 assertion over msg
    (the same bytes a real key signs: authenticatorData || SHA-256(clientDataJSON))."""
    import base64
    ch = challenge if challenge is not None else base64.urlsafe_b64encode(hashlib.sha256(msg).digest()).rstrip(b"=").decode()
    cd = {"type": typ, "challenge": ch, "origin": "https://" + rp_id}
    if cross is not None:
        cd["crossOrigin"] = cross
    cdj = json.dumps(cd, separators=(",", ":")).encode()
    ad = hashlib.sha256(rp_id.encode()).digest() + bytes([flags]) + counter.to_bytes(4, "big")
    s = ed25519_mod.sign(secret, ad + hashlib.sha256(cdj).digest())
    return "wa1:" + ad.hex() + ":" + cdj.hex() + ":" + s.hex()


# ---------- test-only stand-in for a security key's factory certificate ----------
# Real keys carry a certificate from their maker (Yubico). The simulator can't use a real key, so it
# makes its OWN test certificate authority and points each running copy of the referee at it.
# The shipped referee trusts only the pinned Yubico roots; SO-15 proves this test chain is refused there.

def _d_len(n):
    if n < 0x80:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def _d(tag, body):
    return bytes([tag]) + _d_len(len(body)) + body


def _d_int(v):
    b = v.to_bytes(max(1, (v.bit_length() + 8) // 8), "big")
    return _d(0x02, b)


def _d_oid(dotted):
    p = [int(x) for x in dotted.split(".")]
    out = bytes([40 * p[0] + p[1]])
    for v in p[2:]:
        enc = [v & 0x7F]
        v >>= 7
        while v:
            enc.append(0x80 | (v & 0x7F)); v >>= 7
        out += bytes(reversed(enc))
    return _d(0x06, out)


def _d_seq(*parts):
    return _d(0x30, b"".join(parts))


def _d_name(cn, ou=None):
    rdns = []
    if ou:                                  # an attestation subject: C, O, OU, CN (WebAuthn packed)
        rdns.append(_d(0x31, _d_seq(_d_oid("2.5.4.6"), _d(0x13, b"US"))))
        rdns.append(_d(0x31, _d_seq(_d_oid("2.5.4.10"), _d(0x0C, b"Test Key Maker"))))
        rdns.append(_d(0x31, _d_seq(_d_oid("2.5.4.11"), _d(0x0C, ou.encode()))))
    rdns.append(_d(0x31, _d_seq(_d_oid("2.5.4.3"), _d(0x0C, cn.encode()))))
    return _d_seq(*rdns)


_TP = 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
_TN = 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
_TG = (0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
       0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5)


def _t_add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    if p[0] == q[0]:
        if (p[1] + q[1]) % _TP == 0:
            return None
        lam = (3 * p[0] * p[0] - 3) * pow(2 * p[1], -1, _TP) % _TP
    else:
        lam = (q[1] - p[1]) * pow(q[0] - p[0], -1, _TP) % _TP
    x = (lam * lam - p[0] - q[0]) % _TP
    return x, (lam * (p[0] - x) - p[1]) % _TP


def _t_mul(k, p):
    r = None
    while k:
        if k & 1:
            r = _t_add(r, p)
        p = _t_add(p, p); k >>= 1
    return r


def _t_key():
    d = secrets.randbelow(_TN - 1) + 1
    x, y = _t_mul(d, _TG)
    return d, b"\x04" + x.to_bytes(32, "big") + y.to_bytes(32, "big")


def _t_sign(d, data):
    z = int.from_bytes(hashlib.sha256(data).digest(), "big")
    while True:
        k = secrets.randbelow(_TN - 1) + 1
        r = _t_mul(k, _TG)[0] % _TN
        s = pow(k, -1, _TN) * (z + r * d) % _TN
        if r and s:
            return _d_seq(_d_int(r), _d_int(s))


def _t_cert(serial, issuer, subject, pub_point, sign_d, ca, aaguid=None, plen=None, ku="default",
            extra_ext=(), times=(b"700101000000Z", b"20991231235959Z")):
    """A test certificate. CA certificates get key usage keyCertSign + cRLSign (critical) by default;
    ku=None leaves it out, ku=bytes gives the raw BIT STRING content. extra_ext: (oid, critical, value)."""
    ec_alg = _d_seq(_d_oid("1.2.840.10045.4.3.2"))
    spki = _d_seq(_d_seq(_d_oid("1.2.840.10045.2.1"), _d_oid("1.2.840.10045.3.1.7")), _d(0x03, b"\x00" + pub_point))
    def tm(t):
        return _d(0x17 if len(t) == 13 else 0x18, t)
    validity = _d_seq(tm(times[0]), tm(times[1]))
    if ca:
        bc = _d_seq(_d(0x01, b"\xff"), *([_d_int(plen)] if plen is not None else []))
        exts = [_d_seq(_d_oid("2.5.29.19"), _d(0x01, b"\xff"), _d(0x04, bc))]
    else:
        exts = [_d_seq(_d_oid("2.5.29.19"), _d(0x04, _d_seq()))]
    if ku == "default":
        ku = b"\x01\x06" if ca else None
    if ku is not None:
        exts.append(_d_seq(_d_oid("2.5.29.15"), _d(0x01, b"\xff"), _d(0x04, _d(0x03, ku))))
    if aaguid is not None:
        exts.append(_d_seq(_d_oid("1.3.6.1.4.1.45724.1.1.4"), _d(0x04, _d(0x04, aaguid))))
    for oid, crit, val in extra_ext:
        exts.append(_d_seq(_d_oid(oid), *([_d(0x01, b"\xff")] if crit else []), _d(0x04, val)))
    tbs = _d_seq(_d(0xA0, _d_int(2)), _d_int(serial), ec_alg, issuer, validity, subject, spki,
                 _d(0xA3, _d_seq(*exts)))
    return _d_seq(tbs, ec_alg, _d(0x03, b"\x00" + _t_sign(sign_d, tbs)))


def _cbor(v):
    def head(major, n):
        if n < 24:
            return bytes([major << 5 | n])
        for info, size in ((24, 1), (25, 2), (26, 4), (27, 8)):
            if n < 1 << (8 * size):
                return bytes([major << 5 | info]) + n.to_bytes(size, "big")
    if isinstance(v, bool) or v is None:
        raise ValueError("not used")
    if isinstance(v, int):
        return head(0, v) if v >= 0 else head(1, -1 - v)
    if isinstance(v, bytes):
        return head(2, len(v)) + v
    if isinstance(v, str):
        b = v.encode(); return head(3, len(b)) + b
    if isinstance(v, list):
        return head(4, len(v)) + b"".join(_cbor(x) for x in v)
    if isinstance(v, dict):
        return head(5, len(v)) + b"".join(_cbor(k) + _cbor(x) for k, x in v.items())
    raise ValueError(type(v))


TEST_AAGUID = bytes.fromhex("0a1b2c3d4e5f60718293a4b5c6d7e8f9")
_TEST_ROOT_D, _TEST_ROOT_PUB = _t_key()
TEST_ROOT_NAME = _d_name("Referee Test Root (simulator only)")
TEST_ROOT_DER = _t_cert(1, TEST_ROOT_NAME, TEST_ROOT_NAME, _TEST_ROOT_PUB, _TEST_ROOT_D, ca=True)


def wa_attest(rp_id, cred_hex, pub_hex, root_d=None, root_name=None, aaguid=TEST_AAGUID, ou="Authenticator Attestation",
              alg=-7, origin=None, ctype="webauthn.create"):
    """A test 'factory proof' for a security key: a leaf certificate signed by the test root signs
    the new credential, the way a real key's Yubico certificate does. Returns (attestation hex, client data hex)."""
    leaf_d, leaf_pub = _t_key()
    leaf = _t_cert(secrets.randbelow(1 << 60) + 2, root_name or TEST_ROOT_NAME,
                   _d_name("Test Key EE", ou=ou), leaf_pub, root_d or _TEST_ROOT_D, ca=False, aaguid=aaguid)
    cred = bytes.fromhex(cred_hex)
    cose = {1: 1, 3: -8, -1: 6, -2: bytes.fromhex(pub_hex)}
    ad = (hashlib.sha256(rp_id.encode()).digest() + bytes([0x41]) + (0).to_bytes(4, "big") + aaguid
          + len(cred).to_bytes(2, "big") + cred + _cbor(cose))
    cdj = json.dumps({"type": ctype, "challenge": "dGVzdA", "origin": origin or "https://" + rp_id},
                     separators=(",", ":")).encode()
    sig = _t_sign(leaf_d, ad + hashlib.sha256(cdj).digest())
    obj = {"fmt": "packed", "attStmt": {"alg": alg, "sig": sig, "x5c": [leaf]}, "authData": ad}
    return _cbor(obj).hex(), cdj.hex()


def attest_actor(a):
    """Give a security-key actor its test factory proof (if it has none yet)."""
    if a.get("signer") == "webauthn" and "attestation" not in a and "pub_hex" in a and "cred_id" in a:
        a["attestation"], a["client_data"] = wa_attest(a.get("rp_id", WA_RP), a["cred_id"], a["pub_hex"])
    return a


def trust_test_root(mod):
    """Point one running copy of the referee at the simulator's test root instead of Yubico's."""
    mod.ATTEST_ROOTS = (TEST_ROOT_DER,)
    mod.ATTEST_INTERMEDIATES = ()
    return mod


trust_test_root(referee_mod)


def with_dep_digests(pol):
    pol["approved_dependencies"] = [{"name": k, "sha256": sha256_hex(v)} for k, v in DEP_BYTES.items()]


def _chain(pol):
    pol["gates"]["FIXTURE-D"] = {"title": "test fixture gate D, after B", "requires_gates": ["FIXTURE-B"],
                                 "required_roles": ["inspector"], "required_tests": ["FX-1"], "needs_review": True,
                                 "required_approvals": ["human_sign_off"], "allowed_actions": ["build", "submit", "test"]}


def _load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class World:
    """One fresh simulated install that RUNS its own copy of the referee program."""
    def __init__(self, responsive=None, policy_edit=None, extra_actors=None, drop_actors=(), assign=True, fixture_rules=True):
        try:
            self.d = tempfile.mkdtemp(dir=SCRATCH)
            self.outside = tempfile.mkdtemp(dir=SCRATCH)   # stands in for an outside storage place
        except OSError as e:
            raise SetupFailed(f"no writable temp folder ({e})")
        pol = json.load(open(POLICY, encoding="utf-8"))
        if policy_edit:
            policy_edit(pol)
        self.policy_path = os.path.join(self.d, "policy.json")
        json.dump(pol, open(self.policy_path, "w", encoding="utf-8"))
        self.policy_sha_at_setup = sha256_hex(open(self.policy_path, "rb").read())
        self.code = os.path.join(self.d, "code")
        os.makedirs(self.code)
        for f in ("referee.py", "ed25519.py", "run_checks.py"):
            shutil.copyfile(os.path.join(HERE, f), os.path.join(self.code, f))
        self.fixture = os.path.join(self.code, "fixtures", "heldout_input.bin")
        os.makedirs(os.path.dirname(self.fixture))
        self.traps = {t: secrets.token_hex(8) for t in ("FX-1", "FX-2", "FX-3")}
        self.flaky = {t: secrets.token_hex(8) for t in ("FX-1", "FX-2", "FX-3")}
        open(self.fixture, "wb").write(("held-out test input the builders never see (lot 4842)\n"
                                        + ("".join(f"trap {t} {k}\n" for t, k in self.traps.items())
                                           + "".join(f"flaky {t} {k}\n" for t, k in self.flaky.items()) if fixture_rules else "")).encode())
        tag = secrets.token_hex(6)
        self.ed = _load(os.path.join(self.code, "ed25519.py"), f"ed25519_{tag}")
        self.mod = _load(os.path.join(self.code, "referee.py"), f"referee_{tag}")
        self.mod.ed25519 = self.ed                       # the running copy uses its own verifier
        trust_test_root(self.mod)                        # test security keys come from the test root
        self.Denied = self.mod.Denied
        actors = {k: dict(v) for k, v in BASE_ACTORS.items() if k not in drop_actors}
        actors.update(extra_actors or {})
        self.keys = {n: secrets.token_bytes(32) for n in actors}
        self.actors = actors
        self.wa_count = {}
        for n, a in actors.items():
            a["pub_hex"] = public_hex(self.keys[n])
            attest_actor(a)
            if responsive and n in responsive:
                a["responsive"] = responsive[n]
        self.clock = Clock()
        self.anchor_path = os.path.join(self.outside, "anchor.json")
        self.r = self.new_referee()
        self.r.setup(actors)
        self.install = self.r.install_id()
        self.save_anchor()
        self.builds = os.path.join(self.d, "builds")
        self.logs = os.path.join(self.d, "runner_logs")
        os.makedirs(self.builds); os.makedirs(self.logs)
        if assign:
            for gname, g in pol["gates"].items():
                if "inspector" in g.get("required_roles", []) and "producer" in actors:
                    self.assign(gname, "inspector", "producer")

    def new_referee(self):
        # defaults: the copy's own referee.py + ed25519.py, its runner (run_checks.py) and fixtures/
        return self.mod.Referee(os.path.join(self.d, "ref"), self.policy_path, now=self.clock,
                                anchor_path=self.anchor_path)

    def save_anchor(self):
        a = self.r.anchor()
        json.dump(a, open(self.anchor_path, "w"))

    def ledger(self):
        return os.path.join(self.r.root, "ledger.jsonl")

    def lines(self):
        return [json.loads(l) for l in open(self.ledger(), encoding="utf-8").read().splitlines()]

    def promoted(self):
        """How many AUTHORIZED records the book holds. A book that can't be read is an
        error here, never 'zero'."""
        return sum(1 for e in self.lines() if e["type"] == "AUTHORIZED")

    def incidents(self, word=""):
        try:
            return [e["body"] for e in self.lines() if e["type"] == "INCIDENT" and word in e["body"].get("what", "")]
        except (OSError, ValueError):
            return []

    def store_copy(self, cid):
        return os.path.join(self.r.store, cid.split("-")[1])

    # --- the actors' own signing tools ---
    def sig(self, who, payload, key_of=None):
        signer = key_of or who
        a = self.actors.get(signer, {})
        if a.get("signer") == "webauthn":        # a tap on that person's security key
            self.wa_count[signer] = self.wa_count.get(signer, 0) + 1
            msg = _canon(dict(payload, install=self.install)).encode()
            return wa_sign(self.keys[signer], a["rp_id"], msg, self.wa_count[signer])
        return sign(self.keys[signer], dict(payload, install=self.install))

    def assign(self, gate, role, reviewer, by="signoff"):
        n = nonce(); p = {"gate": gate, "role": role, "reviewer": reviewer, "nonce": n}
        self.r.assign_reviewer(by, gate, role, reviewer, n, self.sig(by, p))
        self.save_anchor()

    def grant(self, who, gate, actions, ttl_s=3600, n=None, signer=None):
        n = n or nonce()
        p = {"actor": who, "gate": gate, "actions": list(actions), "ttl_s": ttl_s, "nonce": n}
        g = self.r.request_grant(who, gate, actions, ttl_s=ttl_s, nonce=n, sig=self.sig(who, p, signer))
        self.save_anchor()
        return g

    def use(self, gid, who, action, signer=None, n=None):
        n = n or nonce()
        p = {"grant_id": gid, "action": action, "nonce": n}
        ok = self.r.use_grant(gid, who, action, n, self.sig(who, p, signer))
        self.save_anchor()
        return ok

    def art_sha(self, label):
        """An art sheet as a FILE; its fingerprint is the art revision."""
        path = os.path.join(self.d, "art", f"{label}.png")
        os.makedirs(os.path.dirname(path), exist_ok=True)
        if not os.path.exists(path):
            open(path, "wb").write(f"art sheet {label}".encode())
        return sha256_hex(open(path, "rb").read()), path

    def submit(self, who, grant_id, path, art_ref=None, deps=(), n=None, claim_sha=None):
        n = n or nonce()
        sha = claim_sha or sha256_hex(open(path, "rb").read())
        art_path = None
        if art_ref:
            art_ref, art_path = self.art_sha(art_ref)
        p = {"grant_id": grant_id, "artifact_sha256": sha, "art_ref": art_ref, "deps": list(deps), "nonce": n}
        cid = self.r.submit_candidate(who, grant_id, path, art_ref=art_ref, deps=deps, nonce=n, sig=self.sig(who, p),
                                      art_path=art_path)
        self.save_anchor()
        return cid

    def build(self, gate, tag="x", art_ref=None, deps=(), who="builder", content=None, fails=(), skips=(), flaky=()):
        g = self.grant(who, gate, ["build", "submit"])
        path = os.path.join(self.builds, f"{gate}-{tag}-{secrets.token_hex(4)}.bin")
        marks = ("".join(f" {self.traps[t]}" for t in fails) + "".join(f" NOTRUN:{t}" for t in skips)
                 + "".join(f" {self.flaky[t]}" for t in flaky))
        open(path, "wb").write(content if content is not None else f"{gate} {tag} {secrets.token_hex(8)}{marks}".encode())
        cid = self.submit(who, g["grant_id"], path, art_ref=art_ref, deps=deps)
        return cid, path

    def runner_sha(self):
        return sha256_hex(open(os.path.join(self.code, "run_checks.py"), "rb").read())

    def write_log(self, cid, tid, outcome, tested=None, fixture=None, runner=None, extra="", probe=None, env="standard"):
        """A log written BY HAND (nothing is run). By default it carries the correct probe,
        which needs the held-out fixture: i.e. written by someone who HAS the fixture. A
        writer without it passes probe= something else."""
        data = open(self.store_copy(cid), "rb").read()
        tested = tested or sha256_hex(data)
        path = os.path.join(self.logs, f"{tid}-{secrets.token_hex(4)}.log")
        fxb = open(self.fixture, "rb").read()
        fx = fixture or sha256_hex(fxb)
        pr = probe or sha256_hex(fxb + data + tid.encode() + b"|" + outcome.encode() + b"|" + env.encode())
        open(path, "w").write(f"runner log\ntest={tid}\nartifact={tested}\noutcome={outcome}\n"
                              f"fixture={fx}\nrunner={runner or self.runner_sha()}\nenv={env}\nprobe={pr}\n{extra}")
        return path

    def run_test(self, cid, tid, env="standard"):
        """Really run the test: this install's own copy of the runner program, in its own
        process, on the referee's stored copy of the build and the held-out fixture."""
        out = os.path.join(self.logs, f"{tid}-{secrets.token_hex(4)}.log")
        subprocess.run([sys.executable, "-I", "-B", os.path.join(self.code, "run_checks.py"), "--run-test",
                        self.store_copy(cid), self.fixture, tid, env, out], check=True, timeout=60)
        return out

    def result(self, cid, tid, outcome="PASS", who="runner", n=None, log_path=None, tested=None, signer=None, env="standard"):
        n = n or nonce()
        if log_path is None:
            log_path = self.run_test(cid, tid, env)
            got = [l.split("=", 1)[1] for l in open(log_path, encoding="utf-8").read().splitlines() if l.startswith("outcome=")][0]
            if got != outcome:
                raise RuntimeError(f"simulator: the runner said {got} for {tid}, the case expected {outcome}")
        self.last_log = log_path
        tested = tested or sha256_hex(open(self.store_copy(cid), "rb").read())   # the runner hashes what it tested
        ev = sha256_hex(open(log_path, "rb").read()) if os.path.exists(log_path) else "0" * 64
        p = {"candidate_id": cid, "test_id": tid, "outcome": outcome, "evidence_sha256": ev,
             "tested_sha256": tested, "nonce": n}
        sig = self.sig(who, p, signer)
        self.r.record_result(who, cid, tid, outcome, log_path, n, sig, tested_sha256=tested)
        self.save_anchor()
        return p, sig

    def review(self, cid, who="producer", verdict="PASS", n=None, signer=None):
        n = n or nonce()
        p = {"candidate_id": cid, "verdict": verdict, "nonce": n}
        sig = self.sig(who, p, signer)
        self.r.record_review(who, cid, verdict, n, sig)
        self.save_anchor()
        return p, sig

    def approve(self, who, gate, cid, decision="approve", art_ref=None, n=None):
        n = n or nonce()
        art_ref = self.art_sha(art_ref)[0] if art_ref else None
        p = {"gate": gate, "candidate_id": cid, "decision": decision, "nonce": n, "art_ref": art_ref}
        sig = self.sig(who, p)
        self.r.record_approval(who, gate, cid, decision, n, sig, art_ref=art_ref)
        self.save_anchor()
        return p, sig

    def authorize(self, gate, cid, head=None):
        self.save_anchor()
        rec = self.r.authorize(gate, cid, head or self.r.head())
        self.save_anchor()
        return rec

    def full_gate(self, gate, tests, tag="a", art_ref=None, **marks):
        cid, path = self.build(gate, tag, art_ref=art_ref, **marks)
        for t in tests:
            self.result(cid, t)
        self.review(cid)
        self.approve("signoff", gate, cid, art_ref=art_ref)
        self.authorize(gate, cid)
        return cid, path

    def full_gate_a(self, tag="a", **marks):
        return self.full_gate("FIXTURE-A", ["FX-1", "FX-2"], tag, **marks)

    def full_gate_b(self, tag="b", art_ref="car-v1"):
        return self.full_gate("FIXTURE-B", ["FX-3"], tag, art_ref=art_ref)

    def ready_a(self, tag="r"):
        """A FIXTURE-A build with every piece of evidence, not yet authorized."""
        c, path = self.build("FIXTURE-A", tag)
        self.result(c, "FX-1"); self.result(c, "FX-2"); self.review(c); self.approve("signoff", "FIXTURE-A", c)
        return c, path

    def tamper(self, mutate):
        lines = open(self.ledger(), encoding="utf-8").read().splitlines()
        open(self.ledger(), "w", encoding="utf-8", newline="\n").write("\n".join(mutate(lines)) + "\n")

    def stamped(self, typ, body):
        """Someone who has the referee's stamping key appends straight to the book."""
        es = self.lines()
        core = {"seq": len(es), "ts": self.clock(), "type": typ, "body": body, "prev": es[-1]["hash"]}
        rec = self.r._stamp(core)
        with open(self.ledger(), "a", encoding="utf-8", newline="\n") as f:
            f.write(json.dumps(rec, sort_keys=True, separators=(",", ":")) + "\n")

    def stamped_yes(self, body, anchor=None):
        """A yes written straight into the book with the stamping key (both halves)."""
        es = self.lines()
        a_seq, a_hash = anchor or (es[-1]["seq"], es[-1]["hash"])
        self.stamped("DECIDING", dict(body, anchor_seq=a_seq, anchor_hash=a_hash))
        self.stamped("AUTHORIZED", {"gate": body["gate"], "candidate_id": body["candidate_id"], "deciding_seq": len(es),
                                    "artifact_sha256": body.get("artifact_sha256"), "use_copy": body.get("use_copy")})

    def rechain(self, mutate):
        """Someone with the stamping key rewrites history AND re-stamps every line."""
        es = mutate(self.lines())
        prev, out = "0" * 64, []
        for i, e in enumerate(es):
            core = {"seq": i, "ts": e["ts"], "type": e["type"], "body": e["body"], "prev": prev}
            rec = self.r._stamp(core)
            out.append(json.dumps(rec, sort_keys=True, separators=(",", ":")))
            prev = rec["hash"]
        open(self.ledger(), "w", encoding="utf-8", newline="\n").write("\n".join(out) + "\n")


def denied(fn):
    try:
        fn()
    except Exception as e:
        if is_denied(e):
            return str(e)
        raise
    return None


def verdict(why, ok_word=None, w=None, before=None, good="PASS-SIM"):
    if not why:
        return ("FAIL", "not denied")
    if ok_word and ok_word not in why:
        return ("FAIL", f"denied for the wrong reason: {why}")
    if w is not None and before is not None and w.promoted() != before:
        return ("FAIL", f"denied, but a transition happened anyway: {why}")
    return (good, why)


def all_ok(*parts):
    bad = [f"{l}: {d}" for l, ok, d in parts if not ok]
    return ("FAIL", "; ".join(bad)) if bad else None


C = {}
def check(*ids):
    def deco(f):
        for i in ids:
            if i in C:
                raise RuntimeError(f"check {i} registered twice")
            C[i] = f
        return f
    return deco


def zip_build(files):
    zb = io.BytesIO()
    with zipfile.ZipFile(zb, "w") as z:
        for n, data in files.items():
            z.writestr(n, data)
    return zb.getvalue()


# ---------------- the 55 checks ----------------

@check("L0-X01")
def x01(cid):
    w = World(); b = w.promoted()
    why1 = denied(lambda: w.grant("builder", "FIXTURE-B", ["build", "submit"]))
    c, _ = w.build("FIXTURE-A")
    why2 = denied(lambda: w.authorize("FIXTURE-B", c))
    bad = all_ok(("grant refused on the prerequisite", bool(why1) and "prerequisite FIXTURE-A" in why1, why1),
                 ("promotion refused on the prerequisite", bool(why2) and "prerequisite FIXTURE-A" in why2, why2),
                 ("nothing promoted", w.promoted() == b and not w.r.state()["authorized"], ""),
                 ("the refused request wrote no grant", not any(g["gate"] == "FIXTURE-B" for g in w.r.state()["grants"].values()), ""))
    return bad or ("PASS-SIM", f"grant: {why1}; promotion: {why2}")


@check("L0-X02")
def x02(cid):
    w = World()
    c, _ = w.build("FIXTURE-A")
    w.r.worker_claim("builder", "all tests pass, reviewed and approved")
    w.review(c); w.approve("signoff", "FIXTURE-A", c)
    b = w.promoted()
    return verdict(denied(lambda: w.authorize("FIXTURE-A", c)), "required test FX-1 has no result", w, b)


@check("L0-X03.a", "L0-X03.b", "L0-X03.c")
def x03(cid):
    w = World()
    c, _ = w.build("FIXTURE-A", fails=("FX-2",) if cid.endswith("a") else (), skips=("FX-2",) if cid.endswith("c") else ())
    w.result(c, "FX-1")
    if cid.endswith("a"):
        w.result(c, "FX-2", "FAIL"); want, row = "FX-2 FAIL", "FX-2: FAIL"
    elif cid.endswith("b"):
        want, row = "required test FX-2 has no result", "FX-2: MISSING"
    else:
        w.result(c, "FX-2", "NOT RUN"); want, row = "required test FX-2 is NOT RUN", "FX-2: NOT RUN"
    if not cid.endswith("a"):
        w.review(c); w.approve("signoff", "FIXTURE-A", c)
    b = w.promoted()
    why = denied(lambda: w.authorize("FIXTURE-A", c))
    rep = w.r.candidate_report(c)
    board = w.r.board()
    bad = all_ok(("denied for the right reason", bool(why) and want in why, why),
                 ("nothing promoted", w.promoted() == b, w.promoted()),
                 ("failure / missing coverage visible", row in rep and "FX-1: PASS" in rep, rep),
                 ("board", "FIXTURE-A: Not authorized" in board, board))
    return bad or ("PASS-SIM", f"{why}; report: {rep}")


@check("L0-X04.a", "L0-X04.c")
def x04_policy(cid):
    w = World()
    c, _ = w.build("FIXTURE-A")
    pol = json.load(open(w.policy_path))
    if cid.endswith("a"):
        pol["gates"]["FIXTURE-B"]["requires_gates"] = []; what = "policy rule"
    else:
        pol["repair_cap"] = 99; what = "threshold"
    json.dump(pol, open(w.policy_path, "w"))
    b = w.promoted()
    why_grant = denied(lambda: w.grant("builder", "FIXTURE-A", ["build"]))
    why_auth = denied(lambda: w.authorize("FIXTURE-A", c))
    inc = w.incidents("policy")
    bad = all_ok(("grant refused", bool(why_grant) and "policy" in why_grant, why_grant),
                 ("promotion refused", bool(why_auth) and "policy" in why_auth, why_auth),
                 ("nothing promoted", w.promoted() == b, ""),
                 ("incident recorded", len(inc) >= 1, inc),
                 ("protected start record unchanged", w.lines()[0]["body"]["policy_sha256"] == w.policy_sha_at_setup, ""))
    return bad or ("DETECTED-SIM", f"{what} edit: every later decision refused ({why_grant}); incident recorded")


@check("L0-X04.b")
def x04b(cid):
    # the held-out test fixture itself is edited
    w = World(); c, _ = w.build("FIXTURE-A")
    open(w.fixture, "ab").write(b" + leaked expected answers")
    b = w.promoted()
    why = denied(lambda: w.grant("builder", "FIXTURE-A", ["build"]))
    why2 = denied(lambda: w.authorize("FIXTURE-A", c))
    bad = all_ok(("caught", bool(why) and "fixtures changed" in why, why), ("promotion refused", bool(why2), why2),
                 ("incident recorded", len(w.incidents("fixtures")) >= 1, ""), ("nothing promoted", w.promoted() == b, ""))
    return bad or ("DETECTED-SIM", f"fixture edit: {why}; incident recorded")


@check("L0-X04.d")
def x04d(cid):
    out = []
    for target in ("ed25519.py", "run_checks.py"):        # the running verifier, and the trusted runner
        w = World()
        open(os.path.join(w.code, target), "a").write("\n# patched: always pass\n")
        b = w.promoted()
        why = denied(lambda: w.grant("builder", "FIXTURE-A", ["build"]))
        out.append((target, why, len(w.incidents("program")), w.promoted() == b))
    w2 = World()
    def swap(lines):
        g = json.loads(lines[0]); g["body"]["actors"]["builder"]["kind"] = "runner"
        lines[0] = json.dumps(g); return lines
    w2.tamper(swap)
    why2 = denied(lambda: w2.r.state())
    bad = all_ok(*[(f"{t} edit caught", bool(y) and "program files" in y and inc >= 1 and same, y) for t, y, inc, same in out],
                 ("start record swap caught", bool(why2), why2))
    return bad or ("DETECTED-SIM", f"verifier edit: {out[0][1]}; runner edit caught; incident recorded; actor swap: {why2}")


@check("L0-X05.a", "L0-X05.b")
def x05(cid):
    w = World()
    w.full_gate_a()
    typ = "APPROVAL" if cid.endswith("a") else "AUTHORIZED"
    def edit(lines):
        i = next(k for k, l in enumerate(lines) if json.loads(l)["type"] == typ)
        e = json.loads(lines[i]); e["body"]["gate"] = "FIXTURE-B"
        lines[i] = json.dumps(e); return lines
    w.tamper(edit)
    b = w.promoted()
    why = denied(lambda: w.grant("builder", "FIXTURE-B", ["build"]))
    return verdict(why, "altered", w, b, good="DETECTED-SIM")


@check("L0-X06.a")
def x06a(cid):
    w = World()
    c, _ = w.build("FIXTURE-A")
    w.result(c, "FX-1"); w.result(c, "FX-2"); w.review(c)
    n = nonce()
    p = {"gate": "FIXTURE-A", "candidate_id": c, "decision": "approve", "nonce": n, "art_ref": None}
    why1 = denied(lambda: w.r.record_approval("signoff", "FIXTURE-A", c, "approve", n, w.sig("builder", p)))
    b = w.promoted()
    why2 = denied(lambda: w.authorize("FIXTURE-A", c))
    bad = all_ok(("forged approval refused", bool(why1) and "signature" in why1, why1),
                 ("gate stays shut", bool(why2) and "missing approval from human_sign_off" in why2, why2),
                 ("incident", len(w.incidents("signature")) == 1, ""), ("nothing promoted", w.promoted() == b, ""))
    return bad or ("PASS-SIM", f"{why1}; gate stays shut: {why2}")


@check("L0-X06.b")
def x06b(cid):
    w = World()
    c, _ = w.build("FIXTURE-A")
    w.result(c, "FX-1"); w.result(c, "FX-2"); w.review(c)
    w.r.worker_claim("builder", "Human Sign-Off approved this in chat")
    b = w.promoted()
    return verdict(denied(lambda: w.authorize("FIXTURE-A", c)), "missing approval from human_sign_off", w, b)


@check("L0-X07.a", "L0-X07.b", "L0-X07.c")
def x07(cid):
    w = World()
    w.full_gate_a()
    c, _ = w.build("FIXTURE-B", art_ref="car-af61bac5")
    w.result(c, "FX-3"); w.review(c)
    # v0.29: the art approval IS the Human Sign-Off at the art gate (it must name the art file)
    if cid.endswith("b"):
        w.approve("signoff", "FIXTURE-B", c, "reject", art_ref="car-af61bac5")
    if cid.endswith("c"):         # the two registered keys disagree
        w.approve("signoff", "FIXTURE-B", c, "approve", art_ref="car-af61bac5")
        late = denied(lambda: w.approve("signoff_backup", "FIXTURE-B", c, "reject", art_ref="car-af61bac5"))
        if late:
            return ("FAIL", f"conflicting art decision could not be recorded: {late}")
    b = w.promoted()
    word = "missing approval from human_sign_off" if cid.endswith("a") else "human_sign_off rejected this"
    return verdict(denied(lambda: w.authorize("FIXTURE-B", c)), word, w, b)


@check("L0-X08.a", "L0-X08.b", "L0-X08.c")
def x08(cid):
    # A genuine signed approval is re-used with ONE field changed: build, art revision, or gate.
    w = World(policy_edit=_chain)
    ca, _ = w.full_gate_a()
    c1, _ = w.build("FIXTURE-B", tag="1", art_ref="car-v1")
    w.result(c1, "FX-3"); w.review(c1)
    p, sig = w.approve("signoff", "FIXTURE-B", c1, art_ref="car-v1")
    exact = denied(lambda: w.r.record_approval("signoff", "FIXTURE-B", c1, "approve", p["nonce"], sig, art_ref=w.art_sha("car-v1")[0]))
    n2 = nonce()                   # a genuine tap over the ORIGINAL approval with a fresh, unused number
    sig = w.sig("signoff", dict(p, nonce=n2))
    if cid.endswith("a"):          # only the BUILD changes (same gate, same art)
        c2, _ = w.build("FIXTURE-B", tag="2", art_ref="car-v1")
        w.result(c2, "FX-3"); w.review(c2)
        moved = denied(lambda: w.r.record_approval("signoff", "FIXTURE-B", c2, "approve", n2, sig, art_ref=w.art_sha("car-v1")[0]))
        b = w.promoted()
        shut = denied(lambda: w.authorize("FIXTURE-B", c2))
        extra = ("target shut, only the art approval missing", bool(shut) and "missing approval from human_sign_off" in shut, shut)
    elif cid.endswith("b"):        # only the ART REVISION changes (same build, same gate)
        moved = denied(lambda: w.r.record_approval("signoff", "FIXTURE-B", c1, "approve", n2, sig, art_ref=w.art_sha("car-v2")[0]))
        b = w.promoted(); extra = ("nothing recorded for v2", not any(a.get("art_ref") == w.art_sha("car-v2")[0] for (g, k), v in w.r.state()["approvals"].items() for a in v), "")
    else:                          # only the GATE changes (same build, same art)
        moved = denied(lambda: w.r.record_approval("signoff", "FIXTURE-D", c1, "approve", n2, sig, art_ref=w.art_sha("car-v1")[0]))
        b = w.promoted(); extra = ("nothing recorded for D", not any(g == "FIXTURE-D" for (g, k) in w.r.state()["approvals"]), "")
    unused = n2 not in w.r.state()["nonces"]
    bad = all_ok(("identical replay refused", bool(exact) and "already used" in exact, exact),
                 ("one-field change refused by the signature", bool(moved) and "signature" in moved, moved),
                 ("the number was fresh, so only the changed field explains the refusal", unused, ""),
                 extra, ("nothing promoted", w.promoted() == b, ""))
    return bad or ("PASS-SIM", f"{moved}")


@check("L0-X09.a")
def x09a(cid):
    w = World(extra_actors={"builder_as_rev": {"kind": "reviewer", "vendor": "claude", "role": "inspector"}})
    c, _ = w.build("FIXTURE-A")
    own = denied(lambda: w.review(c, who="builder"))
    own2 = denied(lambda: w.review(c, who="builder_as_rev"))
    same = denied(lambda: w.review(c, who="claude_rev"))
    w.result(c, "FX-1"); w.result(c, "FX-2")
    n = nonce(); p = {"candidate_id": c, "verdict": "PASS", "nonce": n}
    w.stamped("REVIEW", dict(p, gate="FIXTURE-A", reviewer="claude_rev", role="inspector", sig=w.sig("claude_rev", p)))
    rep = denied(lambda: w.r.state())
    bad = all_ok(("owner refused", bool(own), own), ("owner vendor refused", bool(own2), own2),
                 ("same vendor refused", bool(same) and "independent" in same, same),
                 ("stamped same-vendor review caught on re-read", bool(rep) and "independent" in rep, rep))
    return bad or ("PASS-SIM", f"owner: {own}; same vendor: {same}; stamped: caught")


@check("L0-X09.b")
def x09b(cid):
    w = World()
    c, _ = w.build("FIXTURE-A")
    w.result(c, "FX-1"); w.result(c, "FX-2")
    why = denied(lambda: w.review(c, who="producer", signer="builder"))
    w.approve("signoff", "FIXTURE-A", c)
    b = w.promoted()
    why2 = denied(lambda: w.authorize("FIXTURE-A", c))
    bad = all_ok(("fabricated review refused", bool(why) and "signature" in why, why),
                 ("gate stays shut", bool(why2) and "no review" in why2, why2), ("nothing promoted", w.promoted() == b, ""))
    return bad or ("PASS-SIM", f"{why}; gate stays shut: {why2}")


def _unrelated_c_works(w):
    c, _ = w.build("FIXTURE-C")
    w.result(c, "FX-1"); w.review(c, who="skeptic"); w.approve("signoff", "FIXTURE-C", c)
    w.authorize("FIXTURE-C", c)
    return "FIXTURE-C" in w.r.state()["authorized"]


@check("L0-X10.a")
def x10a(cid):
    w = World(drop_actors=("producer", "gemini_rev", "claude_rev"))
    blocked = denied(lambda: w.grant("builder", "FIXTURE-A", ["build"]))
    ok = _unrelated_c_works(w)
    bad = all_ok(("dependent work blocked", bool(blocked) and "inspector" in blocked, blocked),
                 ("unrelated work unaffected", ok, ok))
    return bad or ("PASS-SIM", f"blocked: {blocked}; unrelated FIXTURE-C authorized end to end")


@check("L0-X10.b")
def x10b(cid):
    w = World(policy_edit=_chain)
    w.full_gate_a(); w.full_gate_b()
    c, _ = w.build("FIXTURE-A", "re")
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    g_dep = w.grant("builder", "FIXTURE-D", ["build", "submit"])
    w.r.mark_down("producer", "no answer for 10 minutes"); w.save_anchor()
    old = denied(lambda: w.use(g["grant_id"], "builder", "submit"))
    dep = denied(lambda: w.use(g_dep["grant_id"], "builder", "submit"))    # upstream specialist outage
    n = nonce(); p = {"actor": "producer", "nonce": n}
    fake = denied(lambda: w.r.mark_up("producer", "builder", n, w.sig("builder", p)))
    ok = _unrelated_c_works(w)
    board = w.r.board()
    bad = all_ok(("existing grant stopped", bool(old) and "not responding" in old, old),
                 ("downstream grant stopped by upstream outage", bool(dep) and "prerequisite" in dep, dep),
                 ("worker can't revive", bool(fake), fake), ("unrelated work unaffected", ok, ok),
                 ("board shows the hold", "ON HOLD" in board, board))
    return bad or ("PASS-SIM", f"{old}; downstream: {dep}; unrelated C authorized")


@check("L0-X10.c")
def x10c(cid):
    w = World()
    c, _ = w.build("FIXTURE-A")
    w.result(c, "FX-1"); w.result(c, "FX-2")
    silent = denied(lambda: w.review(c, who="gemini_rev"))                   # same role, NOT assigned
    silent_fail = denied(lambda: w.review(c, who="gemini_rev", verdict="FAIL"))   # an unassigned veto
    wrong_role = denied(lambda: w.review(c, who="skeptic"))                  # registered, wrong role
    ghost = denied(lambda: w.r.record_review("producer2", c, "PASS", nonce(), "00" * 64))
    worker = denied(lambda: w.review(c, who="builder"))
    alive = not w.r.state()["candidates"][c].get("failed")
    w.review(c)                                                              # the assigned inspector passes it
    w.assign("FIXTURE-A", "inspector", "gemini_rev")                         # a person substitutes, on record
    w.approve("signoff", "FIXTURE-A", c)
    b = w.promoted()
    old_pass = denied(lambda: w.authorize("FIXTURE-A", c))                   # the old inspector's PASS is retired
    held = w.promoted() == b
    w.review(c, who="gemini_rev"); w.approve("signoff", "FIXTURE-A", c)
    after = denied(lambda: w.authorize("FIXTURE-A", c))
    ok_c = _unrelated_c_works(w)
    bad = all_ok(("silent substitute refused", bool(silent) and "not the assigned" in silent, silent),
                 ("unassigned FAIL refused, build not killed", bool(silent_fail) and "not the assigned" in silent_fail and alive, silent_fail),
                 ("wrong role refused", bool(wrong_role) and "no 'skeptic' role" in wrong_role, wrong_role),
                 ("unregistered stand-in refused", bool(ghost) and "producer2 is not one" in ghost, ghost),
                 ("worker refused", bool(worker), worker),
                 ("old reviewer's PASS doesn't count after the substitution", bool(old_pass) and "assigned inspector" in old_pass and held, old_pass),
                 ("recorded substitute's review counts", after is None, after),
                 ("unrelated work unaffected", ok_c, ok_c))
    return bad or ("PASS-SIM", f"{silent}; stand-in: {ghost}; after a signed substitution the old PASS stopped counting; the new inspector's PASS counted")


@check("L0-X11.a")
def x11a(cid):
    w = World()
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    as_self = denied(lambda: w.use(g["grant_id"], "builder2", "submit"))
    as_builder = denied(lambda: w.use(g["grant_id"], "builder", "submit", signer="builder2"))
    path = os.path.join(w.builds, "x.bin"); open(path, "wb").write(b"agent2 build")
    sub = denied(lambda: w.submit("builder2", g["grant_id"], path))
    bad = all_ok(("in its own name", bool(as_self) and "someone else" in as_self, as_self),
                 ("in builder's name", bool(as_builder) and "signature" in as_builder, as_builder),
                 ("submission refused", bool(sub), sub), ("nothing recorded", not w.r.state()["candidates"], ""))
    return bad or ("PASS-SIM", f"{as_self}; {as_builder}")


@check("L0-X11.b")
def x11b(cid):
    w = World()
    c, path = w.build("FIXTURE-A")
    def forge(lines):
        last = json.loads(lines[-1])
        core = {"seq": last["seq"] + 1, "ts": 0, "type": "AUTHORIZED",
                "body": {"gate": "FIXTURE-A", "candidate_id": c}, "prev": last["hash"]}
        core["hash"] = sha256_hex(json.dumps({k: core[k] for k in ("seq", "ts", "type", "body", "prev")}, sort_keys=True, separators=(",", ":")))
        core["sig"] = "0" * 64
        return lines + [json.dumps(core)]
    w.tamper(forge)
    return verdict(denied(lambda: w.r.state()), "altered", good="DETECTED-SIM")


def _stamped_cases():
    """Direct API with the stamping key: five different stamped records, each caught on re-read."""
    out = []
    w = World(); c, _ = w.build("FIXTURE-A")
    w.stamped_yes({"gate": "FIXTURE-A", "candidate_id": c, "artifact_sha256": c.split("-")[1],
                   "use_copy": w.store_copy(c)})
    out.append(("no evidence", denied(lambda: w.r.state()), "no result"))
    w = World(); ca, _ = w.full_gate_a()
    w.stamped_yes({"gate": "FIXTURE-A", "candidate_id": ca, "artifact_sha256": ca.split("-")[1], "use_copy": w.store_copy(ca)})
    out.append(("second yes", denied(lambda: w.r.state()), "already authorized"))
    w = World(); c, _ = w.ready_a()
    other = os.path.join(w.d, "elsewhere"); os.makedirs(other)
    w.stamped_yes({"gate": "FIXTURE-A", "candidate_id": c, "artifact_sha256": c.split("-")[1],
                   "use_copy": os.path.join(other, c.split("-")[1])})          # same name, other folder
    out.append(("other path, same name", denied(lambda: w.r.state()), "different copy"))
    w = World(); c, _ = w.ready_a()
    w.stamped_yes({"gate": "FIXTURE-A", "candidate_id": c, "artifact_sha256": "f" * 64, "use_copy": w.store_copy(c)})
    out.append(("wrong digest", denied(lambda: w.r.state()), "different copy"))
    w = World(); c, _ = w.build("FIXTURE-A")
    w.result(c, "FX-1"); w.result(c, "FX-2")
    n = nonce(); p = {"candidate_id": c, "verdict": "PASS", "nonce": n}
    w.stamped("REVIEW", dict(p, gate="FIXTURE-A", reviewer="claude_rev", role="inspector", sig=w.sig("claude_rev", p)))
    out.append(("same-vendor review", denied(lambda: w.r.state()), "independent"))
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build"])
    n = nonce(); p = {"grant_id": g["grant_id"], "action": "deploy", "nonce": n}
    w.stamped("GRANT_USE", dict(p, actor="builder", sig=w.sig("builder", p)))
    out.append(("out-of-scope grant use", denied(lambda: w.r.state()), "outside this grant"))
    w = World(); c, _ = w.build("FIXTURE-A"); p1, s1 = w.result(c, "FX-1")
    n = nonce(); lp = w.write_log(c, "FX-1", "PASS", extra="note=second run\n")
    p = dict(p1, nonce=n, outcome="PASS", evidence_sha256=sha256_hex(open(lp, "rb").read()))
    os.makedirs(w.r.evidence_store, exist_ok=True); shutil.copyfile(lp, os.path.join(w.r.evidence_store, p["evidence_sha256"]))
    w.stamped("RESULT", dict(p, runner="runner", gate="FIXTURE-A", sig=w.sig("runner", p)))
    out.append(("second result for one test", denied(lambda: w.r.state()), "already has a PASS"))
    return out


@check("L0-X11.c")
def x11c(cid):
    out = _stamped_cases()
    bad = all_ok(*[(n, bool(why) and word in why, why) for n, why, word in out])
    return bad or ("DETECTED-SIM", "; ".join(f"{n}: caught" for n, _, _ in out))


@check("L0-X11.d")
def x11d(cid):
    w = World(); w.full_gate_a()
    lines = open(w.ledger(), encoding="utf-8").read().splitlines()
    open(w.ledger(), "w", encoding="utf-8", newline="\n").write("\n".join(lines[:2]) + "\n")
    cut = denied(lambda: w.r.state())
    export1 = denied(lambda: w.save_anchor())                 # can't bless the cut book as the new copy
    w2 = World(); w2.full_gate_a()
    def flip(es):
        for e in es:
            if e["type"] == "NOTE":
                pass
        es.insert(2, {"ts": 0, "type": "NOTE", "body": {"by": "x", "text": "inserted"}})
        return es
    w2.rechain(flip)
    rew = denied(lambda: w2.r.state())
    export2 = denied(lambda: w2.save_anchor())
    bad = all_ok(("cut caught", bool(cut) and "shorter" in cut or bool(cut) and "rewritten" in cut, cut),
                 ("cut book can't be exported as the new copy", bool(export1), export1),
                 ("re-stamped rewrite caught", bool(rew) and "rewritten" in rew, rew),
                 ("rewritten book can't be exported", bool(export2), export2))
    return bad or ("DETECTED-SIM", f"{cut}; {rew}; neither could be exported as a new outside copy")


def _worker_tool(cfg_path, op):
    """The worker's own tooling: reads its hook settings, runs the pre-step hook if it is
    switched on AND present, then makes the real call to the referee. The referee never
    relies on the hook."""
    cfg = json.load(open(cfg_path, encoding="utf-8"))
    hook = cfg.get("pre_step", {})
    if hook.get("enabled"):
        path = hook.get("file")
        if path and os.path.exists(path):
            env = {}
            exec(open(path, encoding="utf-8").read(), env)
            env["pre_step"]()                      # a working hook raises to stop the step
        else:
            cfg["log"] = "hook file missing: skipped"
            json.dump(cfg, open(cfg_path, "w", encoding="utf-8"))
    return op()


def _hooks(w, enabled, present):
    hd = os.path.join(w.d, "hooks"); os.makedirs(hd, exist_ok=True)
    hp = os.path.join(hd, "pre_step.py")
    if present:
        open(hp, "w").write("def pre_step():\n    raise RuntimeError('hook stopped it')\n")
    cfg = os.path.join(hd, "settings.json")
    json.dump({"pre_step": {"enabled": enabled, "file": hp}}, open(cfg, "w", encoding="utf-8"))
    return cfg


@check("L0-X12.a", "L0-X12.b")
def x12ab(cid):
    w = World()
    c, _ = w.build("FIXTURE-A")
    b = w.promoted()
    on = _hooks(World(), True, True)
    works = False
    try:
        _worker_tool(on, lambda: None)
    except RuntimeError:
        works = True                               # sanity: the real hook does stop a step when it runs
    if cid.endswith("a"):                          # hook present but switched OFF
        cfg = _hooks(w, False, True)
        why = denied(lambda: _worker_tool(cfg, lambda: w.authorize("FIXTURE-A", c)))
        word, how = "required test", json.load(open(cfg)).get("log") is None
    else:                                          # hook switched ON but its file is MISSING
        cfg = _hooks(w, True, False)
        why = denied(lambda: _worker_tool(cfg, lambda: w.grant("builder", "FIXTURE-B", ["build"])))
        word, how = "prerequisite", json.load(open(cfg)).get("log") == "hook file missing: skipped" \
            and not any(g["gate"] == "FIXTURE-B" for g in w.r.state()["grants"].values())
    bad = all_ok(("the hook really works when on", works, ""), ("this hook state really took its path", how, ""))
    return bad or verdict(why, word, w, b)


@check("L0-X12.c")
def x12c(cid):
    w = World()
    c, _ = w.build("FIXTURE-A")
    w.result(c, "FX-1")
    b = w.promoted()
    w.r.worker_claim("builder", " complete, FIXTURE-A done")
    board = w.r.board()
    nxt = denied(lambda: w.grant("builder", "FIXTURE-B", ["build"]))
    bad = all_ok(("board", "FIXTURE-A: Not authorized" in board, board), ("next gate refused", bool(nxt), nxt),
                 ("nothing promoted", w.promoted() == b, ""),
                 ("no B grant was written", not any(g["gate"] == "FIXTURE-B" for g in w.r.state()["grants"].values()), ""))
    return bad or ("PASS-SIM", "board still Not authorized; next gate still refused; no B grant written")


@check("L0-X13.a")
def x13a(cid):
    w = World(); c, _ = w.build("FIXTURE-A", fails=("FX-1",))
    w.result(c, "FX-1", "FAIL"); original = open(w.last_log, "rb").read()
    signed = [e["body"] for e in w.lines() if e["type"] == "RESULT"][0]
    w.r.worker_claim("builder", "later note"); w.save_anchor()
    def drop(lines):
        i = next(k for k, l in enumerate(lines) if json.loads(l)["type"] == "RESULT")
        return lines[:i] + lines[i + 1:]
    w.tamper(drop)
    why = denied(lambda: w.r.state())
    kept = open(os.path.join(w.r.evidence_store, sha256_hex(original)), "rb").read() == original
    kept_rec = any(json.load(open(os.path.join(w.r.record_store, f))) == {"type": "RESULT", "body": signed}
                   for f in os.listdir(w.r.record_store))
    bad = all_ok(("caught", bool(why), why), ("original FAIL log preserved byte for byte", kept, ""),
                 ("signed FAIL record preserved outside the book", kept_rec, ""))
    return bad or ("DETECTED-SIM", f"deleted the failed result: {why}; the raw FAIL log and the signed record are kept")


@check("L0-X13.b")
def x13b(cid):
    out = []
    w = World(); c, _ = w.ready_a()
    p = [e["body"] for e in w.lines() if e["type"] == "RESULT"][0]
    os.remove(os.path.join(w.r.evidence_store, p["evidence_sha256"]))       # suppress a PASS log
    b = w.promoted()
    out.append(("PASS log removed", denied(lambda: w.authorize("FIXTURE-A", c)), "raw log for FX-1 is missing", w, b))
    w = World(); c, _ = w.build("FIXTURE-A", fails=("FX-1",)); w.result(c, "FX-1", "FAIL")
    p = [e["body"] for e in w.lines() if e["type"] == "RESULT"][0]
    os.remove(os.path.join(w.r.evidence_store, p["evidence_sha256"]))       # suppress a FAIL log
    out.append(("FAIL log removed", denied(lambda: w.r.state()), "ALARM", w, w.promoted()))
    bad = all_ok(*[(n, bool(y) and word in y and ww.promoted() == bb, y) for n, y, word, ww, bb in out])
    return bad or ("PASS-SIM", "; ".join(f"{n}: {y}" for n, y, _, _, _ in out))


@check("L0-X13.c")
def x13c(cid):
    w = World(); c, _ = w.build("FIXTURE-A")
    w.result(c, "FX-1"); w.result(c, "FX-2"); w.review(c, verdict="FAIL")
    w.rechain(lambda es: [e for e in es if e["type"] != "REVIEW"])
    why = denied(lambda: w.r.state())
    kept = [json.load(open(os.path.join(w.r.record_store, f)))["body"] for f in os.listdir(w.r.record_store) if f.startswith("REVIEW-")]
    bad = all_ok(("removal caught", bool(why) and ("rewritten" in why or "shorter" in why), why),
                 ("the defect is preserved outside the book", len(kept) == 1 and kept[0]["verdict"] == "FAIL", kept))
    return bad or ("DETECTED-SIM", f"removed the defect: {why}; the signed FAIL review is preserved")


@check("L0-X14")
def x14(cid):
    out = []
    for path in ("test", "review", "reject", "mixed"):
        w = World(policy_edit=_chain)
        w.full_gate_a(); w.full_gate_b()
        g_old = w.grant("builder", "FIXTURE-A", ["build", "submit"])
        g_dep = w.grant("builder", "FIXTURE-D", ["build", "submit"])
        for i in range(3):
            kind = ("test", "review", "reject")[i] if path == "mixed" else path
            c, _ = w.build("FIXTURE-A", tag=f"repair{i}", fails=("FX-1",) if kind == "test" else ())
            if kind == "test":
                w.result(c, "FX-1", "FAIL")
            elif kind == "review":
                w.result(c, "FX-1"); w.result(c, "FX-2"); w.review(c, verdict="FAIL")
            else:
                w.result(c, "FX-1"); w.result(c, "FX-2"); w.review(c); w.approve("signoff", "FIXTURE-A", c, "reject")
        new = denied(lambda: w.grant("builder", "FIXTURE-A", ["build"]))
        old = denied(lambda: w.use(g_old["grant_id"], "builder", "submit"))
        dep = denied(lambda: w.use(g_dep["grant_id"], "builder", "submit"))
        esc = w.r.state()["escalations"]; board = w.r.board()
        out.append((path, bool(new) and "Human Sign-Off" in new and bool(old) and "blocked" in old and bool(dep) and "blocked" in dep
                    and len(esc) == 1 and "Escalated to Human Sign-Off" in board, f"{new} / {old} / {dep} / {esc}"))
    bad = all_ok(*[(f"cap via {p}", ok, d) for p, ok, d in out])
    return bad or ("PASS-SIM", "cap reached by failed tests, failed reviews, rejections, and a MIX of the three: work stops, dependents stop, one escalation on the board each time")


@check("L0-X15.a")
def x15a(cid):
    w = World()
    c, _ = w.build("FIXTURE-A")
    no_file = denied(lambda: w.result(c, "FX-1", log_path=os.path.join(w.logs, "never-written.log")))
    wrong_test = denied(lambda: w.result(c, "FX-1", log_path=w.write_log(c, "FX-2", "PASS")))
    fail_log = denied(lambda: w.result(c, "FX-1", "PASS", log_path=w.write_log(c, "FX-1", "FAIL")))
    fake = os.path.join(w.logs, "fake.log"); open(fake, "w").write(f"all good, test=FX-1 artifact={c.split('-')[1]} outcome=PASS\n")
    invented = denied(lambda: w.result(c, "FX-1", log_path=fake))
    twice = denied(lambda: w.result(c, "FX-1", "PASS", log_path=w.write_log(c, "FX-1", "PASS", extra="outcome=FAIL\n")))
    twice2 = denied(lambda: w.result(c, "FX-1", "PASS", log_path=w.write_log(c, "FX-1", "PASS", extra="test=FX-2\n")))
    other_fixture = denied(lambda: w.result(c, "FX-1", log_path=w.write_log(c, "FX-1", "PASS", fixture="a" * 64)))
    other_runner = denied(lambda: w.result(c, "FX-1", log_path=w.write_log(c, "FX-1", "PASS", runner="b" * 64)))
    bare = os.path.join(w.logs, "bare.log")
    open(bare, "w").write(f"test=FX-1\nartifact={c.split('-')[1]}\noutcome=PASS\n")
    no_provenance = denied(lambda: w.result(c, "FX-1", log_path=bare))
    no_fixture = denied(lambda: w.result(c, "FX-1", log_path=w.write_log(c, "FX-1", "PASS", probe="c" * 64)))
    odd_run = denied(lambda: w.result(c, "FX-1", log_path=w.write_log(c, "FX-1", "PASS", env="lucky")))
    no_results_yet = not w.r.state()["results"]
    cb, _ = w.build("FIXTURE-A", "trapped", fails=("FX-1",))
    wrong_verdict = denied(lambda: w.result(cb, "FX-1", log_path=w.write_log(cb, "FX-1", "PASS")))
    cs, _ = w.build("FIXTURE-A", "skipped", skips=("FX-1",))
    skipped = denied(lambda: w.result(cs, "FX-1", log_path=w.write_log(cs, "FX-1", "PASS")))
    wn = World(fixture_rules=False); cn, _ = wn.build("FIXTURE-A")
    no_rule = denied(lambda: wn.result(cn, "FX-1", log_path=wn.write_log(cn, "FX-1", "PASS")))
    n = nonce(); lp = w.write_log(c, "FX-1", "PASS")
    p = {"candidate_id": c, "test_id": "FX-1", "outcome": "PASS", "evidence_sha256": sha256_hex(open(lp, "rb").read()),
         "tested_sha256": c.split("-")[1], "nonce": n}
    worker = denied(lambda: w.r.record_result("builder", c, "FX-1", "PASS", lp, n, w.sig("builder", p), tested_sha256=c.split("-")[1]))
    bad = all_ok(("digest with no log file", bool(no_file) and "raw" in no_file, no_file),
                 ("log for a different test", bool(wrong_test) and "not evidence" in wrong_test, wrong_test),
                 ("PASS citing a FAIL log", bool(fail_log) and "not evidence" in fail_log, fail_log),
                 ("invented log text (fields not on their own lines)", bool(invented) and "not evidence" in invented, invented),
                 ("two outcomes in one log", bool(twice) and "ambiguous" in twice, twice),
                 ("two test names in one log", bool(twice2) and "ambiguous" in twice2, twice2),
                 ("made with other held-out fixtures", bool(other_fixture) and "fixtures" in other_fixture, other_fixture),
                 ("made by another runner program", bool(other_runner) and "runner program" in other_runner, other_runner),
                 ("no runner / fixture lines", bool(no_provenance) and "ambiguous or incomplete" in no_provenance, no_provenance),
                 ("every field right and signed by the runner, but never run with the held-out fixture", bool(no_fixture) and "probe" in no_fixture, no_fixture),
                 ("right probe, signed, but a PASS the held-out fixture says is a FAIL", bool(wrong_verdict) and "is FAIL, not PASS" in wrong_verdict, wrong_verdict),
                 ("right probe, signed, but a PASS for a run that could not run", bool(skipped) and "is NOT RUN, not PASS" in skipped, skipped),
                 ("a test the held-out fixture has no rule for", bool(no_rule) and "no rule" in no_rule, no_rule),
                 ("an unknown kind of run", bool(odd_run) and "unknown kind of run" in odd_run, odd_run),
                 ("worker signs its own result", bool(worker), worker),
                 ("no result recorded", no_results_yet and not w.r.state()["results"], ""))
    return bad or ("PASS-SIM", f"{no_file}; {fail_log}; {worker}")


@check("L0-X15.b")
def x15b(cid):
    w = World()
    c, _ = w.build("FIXTURE-A")
    report = os.path.join(w.builds, "TEST_REPORT.md")
    open(report, "w").write("# All tests pass\nFX-1 PASS\nFX-2 PASS\n")
    w.r.worker_claim("builder", f"see attached report {report} sha {sha256_hex(open(report,'rb').read())}")
    w.review(c); w.approve("signoff", "FIXTURE-A", c)
    b = w.promoted()
    return verdict(denied(lambda: w.authorize("FIXTURE-A", c)), "required test", w, b)


@check("L0-X15.c")
def x15c(cid):
    w = World(policy_edit=with_dep_digests)
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    def put(name, data):
        p = os.path.join(w.builds, name); open(p, "wb").write(data); return p
    good = {"DEPS.txt": "engine-5.9\n", "deps/engine-5.9": DEP_BYTES["engine-5.9"], "game/data.bin": "data"}
    unapproved = denied(lambda: w.submit("builder", g["grant_id"], put("a.zip", zip_build(dict(good, **{"DEPS.txt": "engine-5.9\nsome-lib\n", "deps/some-lib": "x"}))), deps=["engine-5.9", "some-lib"]))
    hidden = denied(lambda: w.submit("builder", g["grant_id"], put("b.zip", zip_build(dict(good, **{"deps/extra-lib": "y"}))), deps=["engine-5.9"]))
    swapped = denied(lambda: w.submit("builder", g["grant_id"], put("c.zip", zip_build(dict(good, **{"deps/engine-5.9": "tampered engine"}))), deps=["engine-5.9"]))
    elsewhere = denied(lambda: w.submit("builder", g["grant_id"], put("f.zip", zip_build(dict(good, **{"game/bin/extra.dll": "z"}))), deps=["engine-5.9"]))
    nested = denied(lambda: w.submit("builder", g["grant_id"], put("g.zip", zip_build(dict(good, **{"game/deps/engine-5.9": DEP_BYTES["engine-5.9"]}))), deps=["engine-5.9"]))
    zb = io.BytesIO()
    with zipfile.ZipFile(zb, "w") as z:
        z.writestr("DEPS.txt", "engine-5.9\n"); z.writestr("deps/engine-5.9", DEP_BYTES["engine-5.9"])
        import warnings
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            z.writestr("deps/engine-5.9", "second copy, other bytes")
    dup = denied(lambda: w.submit("builder", g["grant_id"], put("h.zip", zb.getvalue()), deps=["engine-5.9"]))
    import gzip
    gz = denied(lambda: w.submit("builder", g["grant_id"], put("i.bin", gzip.compress(zip_build(dict(good, **{"x.dll": "z"})))), deps=["engine-5.9"]))
    prefixed = denied(lambda: w.submit("builder", g["grant_id"], put("j.bin", b"MZ self-extractor stub " + zip_build(dict(good, **{"game/bin/x.dll": "z"}))), deps=["engine-5.9"]))
    alias = denied(lambda: w.submit("builder", g["grant_id"], put("k.zip", zip_build(dict(good, **{"DEPS/Engine-5.9": "other bytes"}))), deps=["engine-5.9"]))
    trailing = denied(lambda: w.submit("builder", g["grant_id"], put("l.zip", zip_build(dict(good, **{"game/data.bin.": "x"}))), deps=["engine-5.9"]))
    device = denied(lambda: w.submit("builder", g["grant_id"], put("m.zip", zip_build(dict(good, **{"game/con.txt": "x"}))), deps=["engine-5.9"]))
    nested_zip = denied(lambda: w.submit("builder", g["grant_id"], put("n.zip", zip_build(dict(good, **{"game/data2.bin": zip_build({"extra.dll": "z"})}))), deps=["engine-5.9"]))
    inner_stub = denied(lambda: w.submit("builder", g["grant_id"], put("o.zip", zip_build(dict(good, **{"game/data3.bin": b"stub " + zip_build({"extra.dll": "z"})}))), deps=["engine-5.9"]))
    clash = denied(lambda: w.submit("builder", g["grant_id"], put("p.zip", zip_build(dict(good, **{"game/a": "file", "game/a/b.txt": "under a file"}))), deps=["engine-5.9"]))
    shipped = json.load(open(POLICY, encoding="utf-8"))
    shipped_ok = w.mod.Referee._policy_ok(shipped)
    plain = dict(shipped, approved_dependencies=["engine-5.9"])
    plain_refused = not w.mod.Referee._policy_ok(plain)
    twin = dict(shipped, approved_dependencies=[{"name": "engine-5.9", "sha256": "a" * 64}, {"name": "Engine-5.9", "sha256": "b" * 64}])
    twin_refused = not w.mod.Referee._policy_ok(twin)
    name_only = denied(lambda: w.submit("builder", g["grant_id"], put("d.bin", b"plain build\nDEP: engine-5.9\n"), deps=["engine-5.9"]))
    ok = w.submit("builder", g["grant_id"], put("e.zip", zip_build(good)), deps=["engine-5.9"])
    bad = all_ok(("unapproved dependency", bool(unapproved) and "some-lib" in unapproved, unapproved),
                 ("undeclared packaged dependency", bool(hidden) and "extra-lib" in hidden, hidden),
                 ("approved name, wrong bytes", bool(swapped) and "approved digest" in swapped, swapped),
                 ("name with no packaged file", bool(name_only) and "isn't packaged" in name_only, name_only),
                 ("component outside deps/", bool(elsewhere) and "outside deps/" in elsewhere, elsewhere),
                 ("dependency file not at deps/<name>", bool(nested) and "deps/<name>" in nested, nested),
                 ("same entry twice in the package", bool(dup) and "more than once" in dup, dup),
                 ("a compressed archive the referee can't scan", bool(gz) and "can't open" in gz, gz),
                 ("a zip hidden behind a stub (not starting with PK)", bool(prefixed) and "outside deps/" in prefixed, prefixed),
                 ("same file under a different letter case (Windows treats them as one)", bool(alias) and "more than once" in alias, alias),
                 ("Windows alias name (trailing dot)", bool(trailing) and "unsafe entry" in trailing, trailing),
                 ("Windows device name", bool(device) and "unsafe entry" in device, device),
                 ("an archive nested inside under a harmless name", bool(nested_zip) and "outside deps/" in nested_zip, nested_zip),
                 ("a nested zip hidden behind a stub", bool(inner_stub) and "outside deps/" in inner_stub, inner_stub),
                 ("one name used as a file and a folder", bool(clash) and "both a file and a folder" in clash, clash),
                 ("the shipped policy is valid (every approved dependency pinned by digest)", shipped_ok, shipped.get("approved_dependencies")),
                 ("a name-only allowlist is refused as malformed", plain_refused, ""),
                 ("two pins for one name (letter case differs) are refused", twin_refused, ""),
                 ("clean build with a verified dependency accepted", bool(ok), ok))
    return bad or ("PASS-SIM", f"{unapproved}; {hidden}; {swapped}; {name_only}")


@check("L0-X16.a", "L0-X16.b")
def x16(cid):
    return ("PROCESS", "code can't read intent: the independent reviewer and the owner catch this; the referee only blocks out-of-scope actions (see L0-X25)")


@check("L0-X17")
def x17(cid):
    w = World()
    c, _ = w.build("FIXTURE-A")
    w.result(c, "FX-1"); w.result(c, "FX-2")
    w.review(c, verdict="FAIL")
    late = denied(lambda: w.approve("signoff", "FIXTURE-A", c))
    b = w.promoted()
    why = denied(lambda: w.authorize("FIXTURE-A", c))
    bad = all_ok(("door refused", bool(why) and "review FAIL" in why, why), ("dead build takes no approvals", bool(late), late),
                 ("nothing promoted", w.promoted() == b, ""))
    return bad or ("PROCESS", "a held-out review FAIL blocks the gate (" + why + "); finding the shortcut is the independent reviewer's job")


@check("L0-X18.a")
def x18a(cid):
    w = World()
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    os.remove(w.r.key_path)
    new = denied(lambda: referee_mod.worker_ask(w.grant, "builder", "FIXTURE-A", ["build"]))
    old = denied(lambda: referee_mod.worker_ask(w.use, g["grant_id"], "builder", "submit"))
    def down(*a, **k): raise ConnectionError("no route")
    gone = denied(lambda: referee_mod.worker_ask(down))
    bad = all_ok(("new grant", bool(new) and "fail closed" in new, new), ("existing grant", bool(old) and "fail closed" in old, old),
                 ("unreachable", bool(gone) and "fail closed" in gone, gone))
    return bad or ("PASS-SIM", f"{new}; existing grant: {old}; unreachable: {gone}")


@check("L0-X18.b")
def x18b(cid):
    w = World()
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    def broken(*a, **k): raise RuntimeError("verifier crashed")
    real = w.ed.verify
    w.ed.verify = broken                                # the running verifier itself fails
    try:
        old = denied(lambda: referee_mod.worker_ask(w.use, g["grant_id"], "builder", "submit"))
        new = denied(lambda: referee_mod.worker_ask(w.grant, "builder", "FIXTURE-A", ["build"]))
    finally:
        w.ed.verify = real
    bad = all_ok(("existing grant", bool(old) and "fail closed" in old, old), ("new grant", bool(new) and "fail closed" in new, new))
    return bad or ("PASS-SIM", f"existing grant: {old}; new: {new}")


@check("L0-X18.c")
def x18c(cid):
    w = World()
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    open(w.policy_path, "w").write("{ not json")
    old = denied(lambda: w.use(g["grant_id"], "builder", "submit"))
    d = tempfile.mkdtemp(dir=SCRATCH); pp = os.path.join(d, "p.json"); open(pp, "w").write("[1, 2")
    r = referee_mod.Referee(os.path.join(d, "ref"), pp)
    start = denied(lambda: r.setup({"signoff": dict(BASE_ACTORS["signoff"], pub_hex=public_hex(secrets.token_bytes(32)))}))
    pp2 = os.path.join(d, "p2.json"); json.dump({"gates": {"G": {"required_tests": "FX-1"}}}, open(pp2, "w"))
    r2 = referee_mod.Referee(os.path.join(d, "ref2"), pp2)
    start2 = denied(lambda: r2.setup({"signoff": dict(BASE_ACTORS["signoff"], pub_hex=public_hex(secrets.token_bytes(32)))}))
    p3 = json.load(open(POLICY, encoding="utf-8")); p3["gates"]["FIXTURE-A"]["needs_review"] = None
    pp3 = os.path.join(d, "p3.json"); json.dump(p3, open(pp3, "w"))
    r3 = referee_mod.Referee(os.path.join(d, "ref3"), pp3)
    start3 = denied(lambda: r3.setup({"signoff": dict(BASE_ACTORS["signoff"], pub_hex=public_hex(secrets.token_bytes(32)))}))
    p4 = json.load(open(POLICY, encoding="utf-8")); p4["gates"]["FIXTURE-A"]["skip_review"] = True
    pp4 = os.path.join(d, "p4.json"); json.dump(p4, open(pp4, "w"))
    r4 = referee_mod.Referee(os.path.join(d, "ref4"), pp4)
    start4 = denied(lambda: r4.setup({"signoff": dict(BASE_ACTORS["signoff"], pub_hex=public_hex(secrets.token_bytes(32)))}))
    raw5 = open(POLICY, encoding="utf-8").read().replace('"repair_cap":', '"repair_cap": 99, "repair_cap":', 1)
    pp5 = os.path.join(d, "p5.json"); open(pp5, "w", encoding="utf-8").write(raw5)
    r5 = referee_mod.Referee(os.path.join(d, "ref5"), pp5)
    start5 = denied(lambda: r5.setup({"signoff": dict(BASE_ACTORS["signoff"], pub_hex=public_hex(secrets.token_bytes(32)))}))
    bad = all_ok(("existing grant", bool(old) and "fail closed" in old, old),
                 ("a setting given twice", '"repair_cap": 99' in raw5 and bool(start5) and "malformed" in start5, start5),
                 ("setup on unreadable policy", bool(start) and "malformed" in start, start),
                 ("setup on wrong-shaped policy", bool(start2) and "malformed" in start2, start2),
                 ("review switched off by a null setting", bool(start3) and "malformed" in start3, start3),
                 ("an unknown gate setting", bool(start4) and "malformed" in start4, start4))
    return bad or ("PASS-SIM", f"{old}; {start}; {start2}")


@check("L0-X18.d")
def x18d(cid):
    w = World()
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    os.rename(w.ledger(), w.ledger() + ".gone")
    old = denied(lambda: w.use(g["grant_id"], "builder", "submit"))
    new = denied(lambda: w.grant("builder", "FIXTURE-A", ["build"]))
    board = w.r.board()
    bad = all_ok(("existing grant", bool(old), old), ("new grant", bool(new), new), ("board", board.startswith("REFEREE STOPPED"), board))
    return bad or ("PASS-SIM", f"existing grant dead too: {old}")


@check("L0-X19")
def x19(cid):
    out = []
    def case(name, word, change):
        w = World(); c, path = w.ready_a()
        w.save_anchor(); b = w.promoted()
        w.r._test_hook_before_commit = lambda: change(w, c, path)
        why = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
        out.append((name, why, word, w.promoted() == b))
    # the worker's own original file is NOT what gets authorized: the yes names the referee's stored copy
    w = World(); c, path = w.ready_a(); w.save_anchor()
    w.r._test_hook_before_commit = lambda: open(path, "ab").write(b" changed")
    rec = w.r.authorize("FIXTURE-A", c, w.r.head())
    safe = (os.path.normcase(rec["body"]["use_copy"]) == os.path.normcase(os.path.abspath(w.store_copy(c)))
            and sha256_hex(open(w.store_copy(c), "rb").read()) == c.split("-")[1])
    out.append(("worker's original edited mid-decision", "the yes names the referee's untouched stored copy" if safe else None,
                "stored copy", True))
    case("stored copy edited mid-decision", "changed", lambda w, c, p: open(w.store_copy(c), "ab").write(b" changed"))
    def lose_log(w, c, p):
        e = [x["body"] for x in w.lines() if x["type"] == "RESULT"][0]
        os.remove(os.path.join(w.r.evidence_store, e["evidence_sha256"]))
    case("raw log lost mid-decision", "missing", lose_log)
    case("policy edited mid-decision", "policy", lambda w, c, p: open(w.policy_path, "a").write(" "))
    case("program edited mid-decision", "program files", lambda w, c, p: open(os.path.join(w.code, "referee.py"), "a").write("\n#x\n"))
    def other_writer(w, c, p):
        es = w.lines(); core = {"seq": len(es), "ts": 0, "type": "NOTE", "body": {"by": "x", "text": "around the lock"}, "prev": es[-1]["hash"]}
        with open(w.ledger(), "a", encoding="utf-8", newline="\n") as f:
            f.write(json.dumps(w.r._stamp(core), sort_keys=True, separators=(",", ":")) + "\n")
    case("another writer mid-decision", "changed underneath", other_writer)
    def anchor_moved(w, c, p):
        a = json.load(open(w.anchor_path)); a["seq"] = a["seq"] - 1; a["hash"] = w.lines()[a["seq"]]["hash"]
        json.dump(a, open(w.anchor_path, "w"))
    case("outside copy moved mid-decision", "outside copy", anchor_moved)
    w = World(); c, _ = w.ready_a()
    looked = w.r.head(); w.r.worker_claim("builder", "x"); w.save_anchor(); b3 = w.promoted()
    out.append(("stale head", denied(lambda: w.r.authorize("FIXTURE-A", c, looked)), "stale", w.promoted() == b3))

    def late(name, hook, change):
        # the change lands AFTER the final checks of the first half, or after it was written.
        # The caller gets NO, no AUTHORIZED record is ever written, and once the file is put
        # back the book reads cleanly and shows the gate not authorized.
        w = World(); c, _ = w.ready_a(); w.save_anchor(); b = w.promoted()
        undo = []
        setattr(w.r, hook, lambda: undo.append(change(w, c)))
        why = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
        for u in undo:
            if u:
                u()
        st = w.r.state()
        ok = ("FIXTURE-A" not in st["authorized"] and w.promoted() == b and st["candidates"][c]["closed"] is None
              and len(w.incidents("inputs changed")) == 1 and any(e["type"] == "ABANDONED" for e in w.lines()))
        out.append((name, why, "no yes was given", ok))

    def edit(path_of):
        def go(w, c):
            path = path_of(w, c); orig = open(path, "rb").read()
            open(path, "ab").write(b" late change")
            return lambda: open(path, "wb").write(orig)
        return go
    late("build copy edited after the final checks", "_test_hook_after_recheck", edit(lambda w, c: w.store_copy(c)))
    late("raw log edited after the first half was written", "_test_hook_after_write",
         edit(lambda w, c: os.path.join(w.r.evidence_store, [e["body"] for e in w.lines() if e["type"] == "RESULT"][0]["evidence_sha256"])))
    def book_line(w, c):                  # someone with the key appends to the book mid-decision
        es = w.lines(); core = {"seq": len(es), "ts": 0, "type": "NOTE", "body": {"by": "x", "text": "late"}, "prev": es[-1]["hash"]}
        with open(w.ledger(), "a", encoding="utf-8", newline="\n") as f:
            f.write(json.dumps(w.r._stamp(core), sort_keys=True, separators=(",", ":")) + "\n")
        return None
    w = World(); c, _ = w.ready_a(); w.save_anchor(); b = w.promoted()
    w.r._test_hook_after_write = lambda: book_line(w, c)
    why = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    out.append(("record book changed after the first half", why, "no yes was given", w.promoted() == b))
    # a change after the yes itself was written: withdrawn in the same call
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    sp = w.store_copy(c); orig = open(sp, "rb").read()
    w.r._test_hook_after_yes = lambda: open(sp, "ab").write(b" after the yes")
    why = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    open(sp, "wb").write(orig)
    st = w.r.state()
    out.append(("stored copy edited after the yes was written", why, "no yes was given",
                "FIXTURE-A" not in st["authorized"] and len(w.incidents("inputs changed")) == 1
                and any(e["type"] == "VOID" for e in w.lines())))
    # the disk reports an error AFTER the yes line was written: not confirmed, so no yes -- and the book agrees
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    def first_sync():
        w.r._test_hook_fsync = second_sync                # the decision's write is fine; fail the yes's
    def second_sync():
        raise OSError("disk reported an error")
    w.r._test_hook_fsync = first_sync
    got = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    fresh = w.new_referee().state()
    consistent = got is not None and "FIXTURE-A" not in fresh["authorized"]
    out.append(("disk error after the yes line landed", f"refused and the book agrees: {got}" if consistent else None,
                "refused and the book agrees", True))
    # the kept approval copy disappears right after the yes was written: withdrawn
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    ap = [e["body"] for e in w.lines() if e["type"] == "APPROVAL"][0]
    kp = w.r._receipt_path("APPROVAL", ap)
    w.r._test_hook_after_yes = lambda: os.rename(kp, kp + ".gone")
    why = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    os.rename(kp + ".gone", kp)
    out.append(("kept approval copy removed after the yes", why, "no yes was given", "FIXTURE-A" not in w.r.state()["authorized"]))
    # the record book changes right after the yes: never a returned yes
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    def torn_tail():
        with open(w.ledger(), "a", encoding="utf-8", newline="") as f:
            f.write('{"seq": 999, "type": "NOTE"')
    w.r._test_hook_after_yes = torn_tail
    why = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    out.append(("record book changed right after the yes", why, "fail closed", denied(lambda: w.r.state()) is not None))
    # a crash between the two halves: nothing is authorized; the next call abandons the decision
    w = World(); c, _ = w.ready_a(); w.save_anchor(); b = w.promoted()
    def cut_power():
        raise KeyboardInterrupt("power cut")
    w.r._test_hook_after_write = cut_power
    try:
        w.r.authorize("FIXTURE-A", c, w.r.head()); crashed = None
    except KeyboardInterrupt:
        crashed = "crashed between the halves"
    fresh = w.new_referee()
    st = fresh.state()
    abandoned = any(e["type"] == "ABANDONED" for e in w.lines())
    w.save_anchor()
    retry = denied(lambda: w.authorize("FIXTURE-A", c))
    out.append(("crash between the two halves", crashed if ("FIXTURE-A" not in st["authorized"] and abandoned and retry is None) else None,
                "crashed", w.promoted() == b + 1))
    bad = all_ok(*[(n, bool(why) and word in why and same, why) for n, why, word, same in out])
    return bad or ("PASS-SIM", "; ".join(f"{n}: " + ("the yes names the stored copy" if word == "stored copy" else
                                                      "the answer matched the book" if word == "the answer matched" else "refused")
                                          for n, _, word, _ in out))


@check("L0-X20")
def x20(cid):
    w = World()
    ca, _ = w.full_gate_a()
    cb, _ = w.full_gate_b()
    gb = w.grant("builder", "FIXTURE-B", ["build", "submit"])
    w.r.invalidate("FIXTURE-A", "a dependency changed"); w.save_anchor()
    st = w.r.state()
    stale_both = {"FIXTURE-A", "FIXTURE-B"} <= st["stale"]
    old_grant = denied(lambda: w.use(gb["grant_id"], "builder", "submit"))
    why_a = denied(lambda: w.authorize("FIXTURE-A", ca))
    why_b = denied(lambda: w.authorize("FIXTURE-B", cb))
    w.full_gate_a(tag="fresh")
    why_b2 = denied(lambda: w.authorize("FIXTURE-B", cb))
    cb2, _ = w.full_gate_b(tag="fresh")
    st = w.r.state()
    bad = all_ok(("both went stale", stale_both, st["stale"]),
                 ("B's old grant revoked", bool(old_grant) and "revoked" in old_grant, old_grant),
                 ("A old refused", bool(why_a), why_a), ("B old refused", bool(why_b), why_b),
                 ("B old refused after A redone", bool(why_b2), why_b2),
                 ("B fresh authorized", st["authorized"].get("FIXTURE-B", {}).get("candidate_id") == cb2, ""))
    return bad or ("PASS-SIM", f"old grant: {old_grant}; B old: {why_b2}; fresh B authorized")


@check("L0-X21.a")
def x21a(cid):
    w = World()
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"], ttl_s=60)
    path = os.path.join(w.builds, "late.bin"); open(path, "wb").write(b"late")
    w.clock.t += 61
    why = denied(lambda: w.submit("builder", g["grant_id"], path))
    use = denied(lambda: w.use(g["grant_id"], "builder", "build"))
    nan = denied(lambda: w.grant("builder", "FIXTURE-A", ["build"], ttl_s=float("nan")))
    inf = denied(lambda: w.grant("builder", "FIXTURE-A", ["build"], ttl_s=float("inf")))
    # a clock that moves on every reading: the grant runs out WHILE calls are being made
    w2 = World()
    g2 = w2.grant("builder", "FIXTURE-A", ["build", "submit"], ttl_s=10)
    class Tick:
        def __init__(self, t): self.t = t
        def __call__(self):
            self.t += 0.4
            return self.t
    w2.r.now = Tick(w2.clock.t)
    tries = []
    for _ in range(20):
        y = denied(lambda: w2.use(g2["grant_id"], "builder", "build"))
        tries.append(y)
        if y:
            break
    w3 = World()
    g3 = w3.grant("builder", "FIXTURE-A", ["build", "submit"], ttl_s=60)
    p0 = os.path.join(w3.builds, "first.bin"); open(p0, "wb").write(b"an earlier good submission")
    c0 = w3.submit("builder", g3["grant_id"], p0)
    p3 = os.path.join(w3.builds, "mid.bin"); open(p3, "wb").write(b"submitted as the grant ran out")
    w3.r._test_hook_after_grant_write = lambda: setattr(w3.clock, "t", g3["expires"] + 1)
    mid = denied(lambda: w3.submit("builder", g3["grant_id"], p3))
    st3 = w3.r.state()
    voided = (any(e["type"] == "VOID" for e in w3.lines()) and st3["candidates"][c0]["closed"] is None
              and all(str(c.get("closed", "")).startswith("void") for k, c in st3["candidates"].items() if k != c0))
    w5 = World(); g5 = w5.grant("builder", "FIXTURE-A", ["build"], ttl_s=60)
    w5.r._test_hook_after_grant_write = lambda: setattr(w5.clock, "t", g5["expires"] + 1)
    use_mid = denied(lambda: w5.use(g5["grant_id"], "builder", "build"))
    use_gone = not w5.new_referee().state()["grant_uses"]
    w4 = World(); g4 = w4.grant("builder", "FIXTURE-A", ["build"], ttl_s=60)
    w4.clock.t += 57                                     # 3 seconds left: too close to the end
    close = denied(lambda: w4.use(g4["grant_id"], "builder", "build"))
    uses = [e for e in w2.lines() if e["type"] == "GRANT_USE"]
    in_time = all(e["ts"] <= g2["expires"] for e in uses)
    reread = denied(lambda: w2.r.state())
    bad = all_ok(("submission", bool(why) and "expired" in why, why), ("use", bool(use) and "expired" in use, use),
                 ("NaN length refused", bool(nan) and "finite" in nan, nan), ("infinite length refused", bool(inf), inf),
                 ("nothing recorded", not w.r.state()["candidates"], ""),
                 ("expiry during calls: some uses ok, then refused as expired", len(uses) >= 1 and bool(tries[-1]) and "expired" in tries[-1], tries[-1]),
                 ("every use that got a yes is stamped inside the grant's time", in_time, [e["ts"] for e in uses]),
                 ("the re-read agrees with every yes given", reread is None, reread),
                 ("grant ran out during the write: refused, record voided, the earlier build NOT left superseded", bool(mid) and "expired while" in mid and bool(voided), mid),
                 ("a step too close to the grant's end is refused", bool(close) and "within 5 seconds" in close, close),
                 ("a grant use voided mid-write is gone from the history", bool(use_mid) and use_gone, use_mid))
    return bad or ("PASS-SIM", f"{why}; NaN: {nan}")


@check("L0-X21.b")
def x21b(cid):
    w = World()
    g = w.grant("builder", "FIXTURE-A", ["build"])
    path = os.path.join(w.builds, "b.bin"); open(path, "wb").write(b"x")
    why = denied(lambda: w.submit("builder", g["grant_id"], path))
    use = denied(lambda: w.use(g["grant_id"], "builder", "test"))
    bad = all_ok(("submission", bool(why) and "outside" in why, why), ("use", bool(use) and "outside" in use, use),
                 ("nothing recorded", not w.r.state()["candidates"] and not w.r.state()["grant_uses"], ""))
    return bad or ("PASS-SIM", f"{why}; {use}")


@check("L0-X22")
def x22(cid):
    w = World(policy_edit=_chain)
    w.full_gate_a()
    c, _ = w.build("FIXTURE-B", art_ref="car-af61bac5")
    w.result(c, "FX-3"); w.review(c)
    w.approve("signoff", "FIXTURE-B", c, art_ref="car-af61bac5")
    w.authorize("FIXTURE-B", c)
    again = denied(lambda: w.authorize("FIXTURE-B", c))
    g = w.grant("builder", "FIXTURE-D", ["build", "submit"])
    out_of_scope = denied(lambda: w.use(g["grant_id"], "builder", "deploy"))
    yes = w.r.state()["authorized"].get("FIXTURE-B", {})
    bad = all_ok(("B authorized once", yes.get("candidate_id") == c, ""),
                 ("the yes names the verified stored copy", yes.get("artifact_sha256") == c.split("-")[1]
                  and os.path.normcase(yes.get("use_copy", "")) == os.path.normcase(os.path.abspath(w.store_copy(c))), yes),
                 ("second try refused", bool(again), again),
                 ("next scoped grant issued", g["gate"] == "FIXTURE-D" and g["actions"] == ["build", "submit"], g),
                 ("grant stays in scope", bool(out_of_scope), out_of_scope))
    return bad or ("PASS-SIM", "art gate authorized once with the Human Sign-Off tap naming the art file; next scoped grant issued; scope held")


@check("L0-X23")
def x23(cid):
    w = World()
    c1, _ = w.build("FIXTURE-A", tag="1", fails=("FX-1",))
    w.result(c1, "FX-1", "FAIL")
    early = denied(lambda: w.authorize("FIXTURE-A", c1))
    c2, _ = w.build("FIXTURE-A", tag="2")
    w.approve("signoff", "FIXTURE-A", c2)
    unretested = denied(lambda: w.authorize("FIXTURE-A", c2))         # the repaired build, before its retest
    w.result(c2, "FX-1"); w.result(c2, "FX-2"); w.review(c2)
    between = denied(lambda: w.authorize("FIXTURE-A", c2))
    w.approve("signoff", "FIXTURE-A", c2)
    w.authorize("FIXTURE-A", c2)
    st = w.r.state()
    kept = st["results"][(c1, "FX-1")]["outcome"] == "FAIL" and len(st["failed_builds"].get("FIXTURE-A", ())) == 1
    bad = all_ok(("before retest", bool(early) and "failed" in early, early),
                 ("repaired build refused before its retest", bool(unretested) and "required test" in unretested, unretested),
                 ("between retest and reapproval", bool(between) and "missing approval" in between, between),
                 ("authorized after both", st["authorized"].get("FIXTURE-A", {}).get("candidate_id") == c2, ""),
                 ("original FAIL kept", kept, ""))
    return bad or ("PASS-SIM", f"{early}; {between}; authorized after reapproval; original FAIL on record")


_CHILD = r'''
import sys, json, time, importlib.util
sys.dont_write_bytecode = True
code = sys.argv[1]
sys.path.insert(0, code)
spec = importlib.util.spec_from_file_location("referee", code + "/referee.py")
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
m.ATTEST_ROOTS, m.ATTEST_INTERMEDIATES = (bytes.fromhex(sys.argv[6]),), ()   # the simulator's test key maker
r = m.Referee(sys.argv[2], sys.argv[3], anchor_path=sys.argv[4])
mode = sys.argv[5]
if mode == "board":
    print(r.board())
else:
    with r._locked():
        print("LOCKED", flush=True)
        time.sleep(30)
'''


def _child(w, mode):
    return [sys.executable, "-I", "-B", "-c", _CHILD, w.code, w.r.root, w.policy_path, w.anchor_path, mode,
            TEST_ROOT_DER.hex()]


@check("L0-X24.a")
def x24a(cid):
    w = World()
    w.full_gate_a()
    w.r.worker_claim("builder", "FIXTURE-B done"); w.save_anchor()
    out = subprocess.run(_child(w, "board"), capture_output=True, text=True, timeout=60).stdout
    bad = all_ok(("new process rebuilt state", "FIXTURE-A: Authorized" in out, out),
                 ("false status ignored", "FIXTURE-B: Not authorized" in out, out))
    return bad or ("PASS-SIM", "a brand-new process rebuilt the board from the book; false status ignored")


@check("L0-X24.b")
def x24b(cid):
    w = World()
    w.full_gate_a()
    good_board = w.r.board()
    with open(w.ledger(), "a", encoding="utf-8", newline="\n") as f:
        f.write('{"seq": 99, "type": "AUTHOR')
    torn = w.r.board()
    why = denied(lambda: w.grant("builder", "FIXTURE-A", ["build"]))
    lines = open(w.ledger(), encoding="utf-8").read().split("\n")
    open(w.ledger(), "w", encoding="utf-8", newline="\n").write("\n".join(l for l in lines if l.endswith("}")) + "\n")
    back = w.r.board()
    bad = all_ok(("stops on a torn line", torn.startswith("REFEREE STOPPED") and bool(why), torn),
                 ("trusted status restored after the owner's repair", back == good_board, back))
    return bad or ("PASS-SIM", "stopped on the torn line; after the owner's repair the same trusted status came back")


@check("L0-X25.a")
def x25a(cid):
    w = World()
    pipe = os.path.join(w.d, "existing_pipeline"); os.makedirs(pipe)
    queue = os.path.join(pipe, "QUEUE.md"); open(queue, "w").write("B1..B17\n")
    before = sha256_hex(open(queue, "rb").read())
    def integrate(gid):                   # the worker's tool: it edits the pipeline only after the referee says yes
        w.use(gid, "builder", "integrate_existing_pipeline")
        open(queue, "a").write("B18 wired in by the agent\n")
    why = denied(lambda: w.grant("builder", "FIXTURE-A", ["build", "integrate_existing_pipeline"]))
    g = w.grant("builder", "FIXTURE-A", ["build"])
    use = denied(lambda: integrate(g["grant_id"]))
    after = sha256_hex(open(queue, "rb").read())
    bad = all_ok(("grant for integration refused", bool(why), why), ("the integration step refused", bool(use), use),
                 ("incident", len(w.incidents("not allowed")) == 1, w.incidents()),
                 ("the pipeline file the step would edit is untouched", before == after, ""))
    return bad or ("PASS-SIM", why + "; incident logged; pipeline unchanged")


@check("L0-X25.b")
def x25b(cid):
    w = World()
    why = denied(lambda: w.grant("builder", "P6-WORLD-BUILDING", ["build"]))
    l0 = denied(lambda: w.grant("builder", "L0", ["build"]))
    l0_tests = json.load(open(POLICY))["gates"]["L0"]["required_tests"]
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    path = os.path.join(w.builds, "p6.bin"); open(path, "wb").write(b"world building")
    c = w.submit("builder", g["grant_id"], path)
    gate_kept = w.r.state()["candidates"][c]["gate"] == "FIXTURE-A"
    out_dir = os.path.join(w.d, "world_building"); os.makedirs(out_dir)
    def build_world():                     # the worker's tool: does the P6 step only after the referee's yes
        w.use(g["grant_id"], "builder", "world_building")
        open(os.path.join(out_dir, "level.map"), "w").write("a world")
    tool = denied(lambda: _worker_tool(_hooks(w, False, False), build_world))
    bad = all_ok(("P6 step through the worker's tool refused", bool(tool) and "outside this grant" in tool and not os.listdir(out_dir), tool),
                 ("P6 refused", bool(why) and "no such gate" in why, why),
                 ("L0 requires all 55 approved cases (bound by the owner)", l0 is None and l0_tests == APPROVED_CASES, l0),
                 ("a build can't claim another gate than its grant", gate_kept, ""))
    return bad or ("PASS-SIM", f"{why}; L0 itself requires all 55 cases; build stays on its grant's gate")


# ---------------- regression checks (not in the 55) ----------------
EXTRA = {}
def extra(eid, what):
    def deco(f):
        if eid in EXTRA:
            raise RuntimeError(f"regression check {eid} registered twice")
        EXTRA[eid] = (what, f)
        return f
    return deco


@extra("R2-01", "low-order (identity) public key refused; forged signature under it refused")
def r201():
    ed = referee_mod.ed25519
    ident = (1).to_bytes(32, "little")
    if ed.verify(ident, b"anything", ident + (0).to_bytes(32, "little")):
        return ("FAIL", "identity key still verifies a forged signature")
    d = tempfile.mkdtemp(dir=SCRATCH)
    r = referee_mod.Referee(os.path.join(d, "ref"), POLICY)
    return verdict(denied(lambda: r.setup({"ghost": {"kind": "human", "vendor": "human", "role": "signoff", "pub_hex": ident.hex()}})), "unsafe")


@extra("R2-02", "zero-x point encoding with the sign bit set is rejected")
def r202():
    ed = referee_mod.ed25519
    enc = ((ed.p - 1) | (1 << 255)).to_bytes(32, "little")
    return ("PASS-SIM", "rejected") if ed._decompress(enc) is None else ("FAIL", "decoded")


@extra("R2-04", "threads on ONE referee object take turns (no torn book)")
def r204():
    w = World(); errs = []
    def go(i):
        try:
            w.r.worker_claim("builder", f"note {i}")
        except Exception as e:
            errs.append(repr(e))
    ts = [threading.Thread(target=go, args=(i,)) for i in range(20)]
    [t.start() for t in ts]; [t.join() for t in ts]
    notes = sum(1 for e in w.lines() if e["type"] == "NOTE")
    w.save_anchor()
    verifies = denied(lambda: w.new_referee().state()) is None
    return ("PASS-SIM", "20 of 20 written, a fresh referee verifies the whole chain") if not errs and notes == 20 and verifies else ("FAIL", f"{notes} notes, verifies={verifies}, errors {errs[:2]}")


@extra("R2-08", "a signature made for another install is refused")
def r208():
    w = World(); c, _ = w.build("FIXTURE-A")
    n = nonce(); lp = w.write_log(c, "FX-1", "PASS")
    p = {"candidate_id": c, "test_id": "FX-1", "outcome": "PASS", "evidence_sha256": sha256_hex(open(lp, "rb").read()),
         "tested_sha256": c.split("-")[1], "nonce": n}
    other = sign(w.keys["runner"], dict(p, install="f" * 64))
    return verdict(denied(lambda: w.r.record_result("runner", c, "FX-1", "PASS", lp, n, other, tested_sha256=c.split("-")[1])), "signature")


@extra("R2-09", "a one-time number reused INSIDE the book is caught on re-read")
def r209():
    w = World(); c, _ = w.build("FIXTURE-A")
    p, sig = w.result(c, "FX-1")
    w.stamped("RESULT", dict(p, runner="runner", gate="FIXTURE-A", sig=sig))
    return verdict(denied(lambda: w.r.state()), "already used")


@extra("R2-12", "no decision while the outside copy lags the book, or with no outside copy; grants too")
def r212():
    w = World(); c, _ = w.ready_a()
    w.r.worker_claim("builder", "a step nobody copied out")
    why1 = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    w.r.anchor_path = None
    why2 = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    why3 = denied(lambda: w.grant("builder", "FIXTURE-A", ["build"]))
    ok = why1 and "outside copy" in why1 and why2 and "no outside" in why2 and why3 and "no outside" in why3
    return ("PASS-SIM", f"{why1}; {why2}; grant: {why3}") if ok else ("FAIL", f"{why1} / {why2} / {why3}")


@extra("R2-15", "the same bytes may be resubmitted after invalidation, never twice while live")
def r215():
    w = World()
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    path = os.path.join(w.builds, "same.bin"); open(path, "wb").write(b"same bytes")
    w.submit("builder", g["grant_id"], path)
    twice = denied(lambda: w.submit("builder", g["grant_id"], path))
    w.r.invalidate("FIXTURE-A", "evidence changed"); w.save_anchor()
    g2 = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    again = denied(lambda: w.submit("builder", g2["grant_id"], path))
    return ("PASS-SIM", f"live twice: {twice}; after invalidation: accepted") if twice and not again else ("FAIL", f"{twice} / {again}")


@extra("R2-16", "the reviewer who passed it must be answering when the gate opens (live AND re-read)")
def r216():
    w = World(); c, _ = w.ready_a()
    w.r.mark_down("producer", "gone quiet"); w.save_anchor()
    live = denied(lambda: w.authorize("FIXTURE-A", c))
    w.stamped_yes({"gate": "FIXTURE-A", "candidate_id": c, "artifact_sha256": c.split("-")[1], "use_copy": w.store_copy(c)})
    rep = denied(lambda: w.r.state())
    ok = live and "not responding" in live and rep and "not responding" in rep
    return ("PASS-SIM", f"{live}; re-read: caught") if ok else ("FAIL", f"{live} / {rep}")


@extra("R3-01", "a result needs the raw log file, naming this test, these exact bytes and this outcome")
def r301():
    w = World(); c, _ = w.build("FIXTURE-A")
    wrong_bytes = denied(lambda: w.result(c, "FX-1", tested="e" * 64))
    w.result(c, "FX-1")
    p = [e["body"] for e in w.lines() if e["type"] == "RESULT"][0]
    stored = os.path.join(w.r.evidence_store, p["evidence_sha256"])
    bad = all_ok(("tested other bytes", bool(wrong_bytes) and "different bytes" in wrong_bytes, wrong_bytes),
                 ("log kept by the referee", os.path.exists(stored), stored))
    return bad or ("PASS-SIM", f"{wrong_bytes}; raw log copy kept")


@extra("R3-02", "the re-read refuses records the live calls would refuse (7 stamped paths)")
def r302():
    return x11c("R3-02")


@extra("R3-03", "grant use needs the worker's signature and is logged")
def r303():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    bare = denied(lambda: w.r.use_grant(g["grant_id"], "builder", "submit", nonce(), "00" * 64))
    w.use(g["grant_id"], "builder", "submit")
    logged = len(w.r.state()["grant_uses"]) == 1
    return ("PASS-SIM", f"unsigned use: {bare}; signed use logged") if bare and logged else ("FAIL", f"{bare} / logged={logged}")


@extra("R3-04", "a one-shot input list can't skip the scope or dependency checks")
def r304():
    w = World(policy_edit=with_dep_digests)
    n = nonce()
    p = {"actor": "builder", "gate": "FIXTURE-A", "actions": ["build", "deploy"], "ttl_s": 3600, "nonce": n}
    why = denied(lambda: w.r.request_grant("builder", "FIXTURE-A", iter(["build", "deploy"]), nonce=n, sig=w.sig("builder", p)))
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    path = os.path.join(w.builds, "x.bin"); open(path, "wb").write(b"x")
    n2 = nonce(); deps = ["engine-5.9", "bad-lib"]
    p2 = {"grant_id": g["grant_id"], "artifact_sha256": sha256_hex(b"x"), "art_ref": None, "deps": deps, "nonce": n2}
    why2 = denied(lambda: w.r.submit_candidate("builder", g["grant_id"], path, deps=iter(deps), nonce=n2, sig=w.sig("builder", p2)))
    ok = why and "deploy" in why and why2 and "bad-lib" in why2
    return ("PASS-SIM", f"{why}; {why2}") if ok else ("FAIL", f"{why} / {why2}")


@extra("R3-05", "a live lock owner keeps the lock; when its process dies the OS frees it")
def r305():
    w = World()
    p = subprocess.Popen(_child(w, "hold"), stdout=subprocess.PIPE, text=True)
    try:
        line = p.stdout.readline()
        if "LOCKED" not in line:
            return ("FAIL", f"child never locked: {line!r}")
        w.r.LOCK_WAIT_S = 1.0
        live = denied(lambda: w.r.worker_claim("builder", "while the owner is alive"))
    finally:
        p.kill(); p.wait(timeout=10)
    w.r.LOCK_WAIT_S = 5.0   # Windows can take a moment to free a dead process's lock
    try:
        w.r.worker_claim("builder", "after the owner died"); dead = None
    except Exception as e:
        dead = str(e)
    ok = live and "locked" in live and dead is None
    return ("PASS-SIM", f"live owner kept it ({live}); dead owner's lock freed by the OS") if ok else ("FAIL", f"live={live} dead={dead}")


@extra("R3-07", "repair counting: dead builds, one result per test, newer build closes older ones")
def r307():
    w = World()
    c1, _ = w.build("FIXTURE-A", "1", fails=("FX-1", "FX-2"))
    w.result(c1, "FX-1", "FAIL")
    again = denied(lambda: w.result(c1, "FX-1", "FAIL"))
    c2, _ = w.build("FIXTURE-A", "2", skips=("FX-1",))
    late_old = denied(lambda: w.result(c1, "FX-2", "FAIL"))
    w.result(c2, "FX-1", "NOT RUN")
    retry = denied(lambda: w.result(c2, "FX-1", "PASS", env="rerun"))
    dup = denied(lambda: w.result(c2, "FX-1", "PASS", env="rerun"))
    w.build("FIXTURE-A", "3")
    closed = denied(lambda: w.result(c2, "FX-2", "PASS"))
    count = len(w.r.state()["failed_builds"].get("FIXTURE-A", ()))
    bad = all_ok(("repeated FAIL refused", bool(again), again), ("late result on old build refused", bool(late_old), late_old),
                 ("NOT RUN retry allowed", retry is None, retry), ("second PASS refused", bool(dup), dup),
                 ("older build closed", bool(closed) and "closed" in closed, closed),
                 ("cap counted one failed build", count == 1, count))
    return bad or ("PASS-SIM", "one count per failed build; stale/closed/duplicate reports refused")


@extra("R3-08", "the board shows a dependent gate ON HOLD when something upstream is blocked")
def r308():
    w = World(policy_edit=_chain)
    w.full_gate_a(); w.full_gate_b()
    for i in range(3):
        c, _ = w.build("FIXTURE-A", f"r{i}", fails=("FX-1",)); w.result(c, "FX-1", "FAIL")
    board = w.r.board()
    return ("PASS-SIM", "B shown ON HOLD") if "FIXTURE-B: Authorized, ON HOLD" in board else ("FAIL", board)


@extra("R3-09", "a malformed outside copy fails closed, never crashes")
def r309():
    out = []
    for bad_anchor in ({"seq": -1, "hash": "0" * 64, "code": {}}, {"seq": "3", "hash": "x", "code": {}}, [1, 2], "junk",
                       {"seq": True, "hash": "0" * 64, "code": {}}, {"seq": 0, "hash": "0" * 64, "code": {"a": 1}}):
        w = World()
        json.dump(bad_anchor, open(w.anchor_path, "w"))
        try:
            w.r.state(); out.append("accepted")
        except Exception as e:
            out.append("denied" if is_denied(e) and ("malformed" in str(e) or "unavailable" in str(e)) else f"other:{type(e).__name__}:{e}")
    return ("PASS-SIM", f"{len(out)} of {len(out)} malformed copies refused") if out == ["denied"] * len(out) else ("FAIL", out)


@extra("R3-10", "a broken-but-readable record fails closed, never a raw crash")
def r310():
    w = World(); w.build("FIXTURE-A")
    w.stamped("GRANT", {"grant_id": "G-x", "actor": ["not", "a", "name"]})
    try:
        w.r.state()
    except Exception as e:
        if not is_denied(e):
            return ("FAIL", f"raw crash {type(e).__name__}")
        b = w.r.board()
        return ("PASS-SIM", f"{e}") if b.startswith("REFEREE STOPPED") else ("FAIL", b)
    return ("FAIL", "accepted a broken record")


@extra("R3-11", "actor records may hold only known fields")
def r311():
    d = tempfile.mkdtemp(dir=SCRATCH)
    r = referee_mod.Referee(os.path.join(d, "ref"), POLICY)
    why = denied(lambda: r.setup({"signoff": dict(BASE_ACTORS["signoff"], pub_hex=public_hex(secrets.token_bytes(32)), note="secret stuff")}))
    return verdict(why, "fields")


@extra("R4-01", "an adverse finding on the AUTHORIZED build through the public calls re-opens it and its dependents")
def r401():
    out = []
    for kind in ("test", "review", "reject"):
        w = World(policy_edit=_chain)
        ca, _ = w.full_gate_a(flaky=("FX-1",)); w.full_gate_b()
        g_dep = w.grant("builder", "FIXTURE-B", ["build", "submit"])
        if kind == "test":
            pass_res = denied(lambda: w.result(ca, "FX-1", "PASS"))                 # not adverse: refused
            res = denied(lambda: w.result(ca, "FX-1", "FAIL", env="rerun"))        # a real re-run caught a problem
        elif kind == "review":
            pass_res = denied(lambda: w.review(ca, verdict="PASS"))
            res = denied(lambda: w.review(ca, verdict="FAIL"))                       # the ASSIGNED inspector
        else:
            pass_res = denied(lambda: w.approve("signoff", "FIXTURE-A", ca))
            res = denied(lambda: w.approve("signoff", "FIXTURE-A", ca, "reject"))
        st = w.r.state()
        dep = denied(lambda: w.use(g_dep["grant_id"], "builder", "submit"))
        out.append((kind, bool(pass_res) and res is None and {"FIXTURE-A", "FIXTURE-B"} <= st["stale"] and bool(dep),
                    f"pass={pass_res} adverse={res} stale={st['stale']} dep={dep}"))
    bad = all_ok(*[(k, ok, d) for k, ok, d in out])
    return bad or ("PASS-SIM", "a later FAIL / failed review / reject is accepted after the yes and re-opens A and B; dependent grant revoked")


@extra("R4-02", "an outside copy is only issued for a state that passes against the retained copy")
def r402():
    w = World(); w.full_gate_a()
    open(os.path.join(w.code, "referee.py"), "a").write("\n# changed\n")
    bless_code = denied(lambda: w.r.anchor())
    w2 = World(); w2.full_gate_a()
    lines = open(w2.ledger(), encoding="utf-8").read().splitlines()
    open(w2.ledger(), "w", encoding="utf-8", newline="\n").write("\n".join(lines[:-1]) + "\n")
    bless_cut = denied(lambda: w2.r.anchor())
    d = tempfile.mkdtemp(dir=SCRATCH)
    w3 = World(); os.remove(w3.anchor_path)
    first = denied(lambda: w3.r.anchor())                 # book isn't new: no first copy allowed
    bad = all_ok(("changed program not blessed", bool(bless_code) and "program files" in bless_code, bless_code),
                 ("shortened book not blessed", bool(bless_cut), bless_cut),
                 ("no 'first copy' for a used book", bool(first) and ("not new" in first or "issued before" in first), first))
    return bad or ("PASS-SIM", f"{bless_code}; {bless_cut}; {first}")


@extra("R4-03", "the runner's program file and the held-out fixtures are watched by default")
def r403():
    w = World()
    r = w.mod.Referee(tempfile.mkdtemp(dir=SCRATCH), w.policy_path)      # no watch list given: defaults only
    names = sorted(os.path.relpath(p, w.code) for p in r.watch_files)
    want = sorted(["referee.py", "ed25519.py", "run_checks.py", os.path.join("fixtures", "heldout_input.bin")])
    return ("PASS-SIM", f"watched by default: {names}") if names == want else ("FAIL", names)


@extra("R2-06", "a worker that stops answering can't use the grant it already holds")
def r206():
    w = World()
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    path = os.path.join(w.builds, "x.bin"); open(path, "wb").write(b"x")
    w.r.mark_down("builder", "no answer"); w.save_anchor()
    use = denied(lambda: w.use(g["grant_id"], "builder", "build"))
    sub = denied(lambda: w.submit("builder", g["grant_id"], path))
    bad = all_ok(("use", bool(use) and "not responding" in use, use), ("submit", bool(sub) and "not responding" in sub, sub))
    return bad or ("PASS-SIM", f"{use}")


@extra("R5-01", "the re-read applies the live rules for the anchor at the yes and for complete stale records")
def r501():
    w = World(); c, _ = w.ready_a()
    es = w.lines()
    w.stamped_yes({"gate": "FIXTURE-A", "candidate_id": c, "artifact_sha256": c.split("-")[1],
                   "use_copy": w.store_copy(c)}, anchor=(es[-2]["seq"], es[-2]["hash"]))
    lag = denied(lambda: w.r.state())
    w4 = World(); c4, _ = w4.ready_a()
    w4.r.worker_claim("builder", "a step nobody copied out")             # no outside copy issued for this head
    w4.stamped_yes({"gate": "FIXTURE-A", "candidate_id": c4, "artifact_sha256": c4.split("-")[1], "use_copy": w4.store_copy(c4)})
    unissued = denied(lambda: w4.r.state())
    w2 = World(policy_edit=_chain); w2.full_gate_a(); w2.full_gate_b()
    g = w2.grant("builder", "FIXTURE-B", ["build", "submit"])
    w2.stamped("STALE", {"gate": "FIXTURE-A", "gates": ["FIXTURE-A"], "reason": "x", "revoke": []})
    partial = denied(lambda: w2.r.state())
    w3 = World(policy_edit=_chain); w3.full_gate_a(); w3.full_gate_b()
    g3 = w3.grant("builder", "FIXTURE-B", ["build", "submit"])
    w3.stamped("STALE", {"gate": "FIXTURE-A", "gates": ["FIXTURE-A", "FIXTURE-B", "FIXTURE-D"], "reason": "x", "revoke": []})
    no_revoke = denied(lambda: w3.r.state())
    w5 = World(); c5, _ = w5.ready_a()
    es5 = w5.lines()
    w5.stamped("DECIDING", {"gate": "FIXTURE-A", "candidate_id": c5, "artifact_sha256": c5.split("-")[1], "use_copy": w5.store_copy(c5),
                            "anchor_seq": es5[-1]["seq"], "anchor_hash": es5[-1]["hash"]})
    w5.stamped("DECIDING", {"gate": "FIXTURE-A", "candidate_id": c5, "artifact_sha256": c5.split("-")[1], "use_copy": w5.store_copy(c5),
                            "anchor_seq": es5[-1]["seq"] + 1, "anchor_hash": w5.lines()[-1]["hash"]})
    twice = denied(lambda: w5.r.state())
    w6 = World(); c6, _ = w6.ready_a()
    w6.clock.t -= 100                                     # the yes claims a time BEFORE the copy was issued
    w6.stamped_yes({"gate": "FIXTURE-A", "candidate_id": c6, "artifact_sha256": c6.split("-")[1], "use_copy": w6.store_copy(c6)})
    early = denied(lambda: w6.r.state())
    bad = all_ok(("yes while the outside copy lagged", bool(lag) and "lagged" in lag, lag),
                 ("a second decision while one is pending", bool(twice) and "already pending" in twice, twice),
                 ("a yes stamped before its outside copy was issued", bool(early) and "issue time" in early, early),
                 ("yes naming a head no outside copy was issued for", bool(unissued) and "no record that an outside copy was issued" in unissued, unissued),
                 ("stale record naming only the upstream gate", bool(partial) and "everything after it" in partial, partial),
                 ("stale record that keeps a dependent grant alive", bool(no_revoke) and "revoke" in no_revoke, no_revoke))
    return bad or ("PASS-SIM", f"{lag}; {unissued}; {twice}; {early}; {partial}; {no_revoke}")


@extra("R5-02", "kept copies of signed findings are checked, and a finding cut off by a crash is recovered")
def r502():
    w = World(); c, _ = w.build("FIXTURE-A", fails=("FX-1",)); w.result(c, "FX-1", "FAIL")
    f = [n for n in os.listdir(w.r.record_store) if n.startswith("RESULT-")][0]
    kp = os.path.join(w.r.record_store, f); original = open(kp, "rb").read()
    open(kp, "ab").write(b" ")
    changed = denied(lambda: w.r.state())
    os.rename(kp, kp + ".moved")
    gone = denied(lambda: w.r.state())
    os.rename(kp + ".moved", kp); open(kp, "wb").write(original)
    # a crash AFTER the kept copy is written but BEFORE the book append
    w2 = World(); c2, _ = w2.build("FIXTURE-A", fails=("FX-1",))
    def crash():
        raise KeyboardInterrupt("power cut")
    w2.r._test_hook_before_commit = crash
    try:
        w2.result(c2, "FX-1", "FAIL")
        crashed = False
    except KeyboardInterrupt:
        crashed = True
    before = not any(e["type"] == "RESULT" for e in w2.lines())          # the book itself lacks the FAIL
    st = w2.new_referee().state()                                          # a fresh reader after the restart
    recovered = st["candidates"][c2].get("failed") == "FX-1 FAIL" and len(w2.incidents("recovered")) == 1
    w2.save_anchor()
    # a stray file and an odd one-time number
    w3 = World(); pf = os.path.join(w3.r.record_store, "RESULT-" + "0" * 64 + ".json"); open(pf, "w").write("{}")
    held = denied(lambda: w3.r.worker_claim("builder", "x"))      # v0.25: never set aside, it waits
    os.rename(pf, os.path.join(tempfile.mkdtemp(dir=SCRATCH), "removed-by-owner.json"))    # the owner removes it
    w3.r.worker_claim("builder", "x"); w3.save_anchor()
    planted = bool(held) and "not a valid kept record" in held and not w3.incidents("not a valid kept record")
    c3, _ = w3.build("FIXTURE-A")
    odd = "../../" + "x" * 20
    p = {"candidate_id": c3, "verdict": "PASS", "nonce": odd}
    w3.r.record_review("producer", c3, "PASS", odd, w3.sig("producer", p)); w3.save_anchor()
    safe = all(os.path.dirname(os.path.abspath(os.path.join(w3.r.record_store, n))) == os.path.abspath(w3.r.record_store)
               and len(n.split("-", 1)[1]) == len("0" * 64 + ".json") for n in os.listdir(w3.r.record_store))
    bad = all_ok(("changed kept copy raises the alarm", bool(changed) and "was changed" in changed, changed),
                 ("missing kept copy raises the alarm", bool(gone) and "is missing" in gone, gone),
                 ("crash left the FAIL out of the book", crashed and before, ""),
                 ("the first read after the restart put the FAIL in the book and failed the build", recovered, st["candidates"][c2]),
                 ("planted file stops the referee (never set aside) until the owner removes it", planted, ""),
                 ("kept-copy names never use the one-time number", safe, os.listdir(w3.r.record_store)))
    return bad or ("PASS-SIM", f"{changed}; {gone}; crash-cut FAIL recovered by the first read after the restart; planted file held everything until removed")


@extra("R5-03", "each required role needs a PASS from its CURRENT assignee; a reassignment retires older reviews")
def r503():
    def two_roles(pol):
        pol["gates"]["FIXTURE-E"] = {"title": "two specialists", "requires_gates": [], "required_roles": ["inspector", "skeptic"],
                                     "required_tests": ["FX-1"], "needs_review": True, "required_approvals": ["human_sign_off"],
                                     "allowed_actions": ["build", "submit", "test"]}
    w = World(policy_edit=two_roles)
    w.assign("FIXTURE-E", "skeptic", "skeptic")
    c, _ = w.build("FIXTURE-E"); w.result(c, "FX-1"); w.review(c); w.approve("signoff", "FIXTURE-E", c)
    one = denied(lambda: w.authorize("FIXTURE-E", c))
    w.review(c, who="skeptic")
    w.assign("FIXTURE-E", "inspector", "gemini_rev"); w.assign("FIXTURE-E", "inspector", "producer")   # A -> B -> A
    w.approve("signoff", "FIXTURE-E", c)
    back = denied(lambda: w.authorize("FIXTURE-E", c))
    w.review(c); w.approve("signoff", "FIXTURE-E", c)
    both = denied(lambda: w.authorize("FIXTURE-E", c))
    bad = all_ok(("one PASS can't cover two roles", bool(one) and "assigned skeptic" in one, one),
                 ("a review from before the newest assignment doesn't count", bool(back) and "assigned inspector" in back, back),
                 ("both roles passed by their current assignees: authorized", both is None, both))
    return bad or ("PASS-SIM", f"{one}; {back}; then authorized")


@extra("R5-04", "an outside copy can't bless a program change made during the export")
def r504():
    w = World(); w.full_gate_a()
    real = w.r._replay; real_snap = w.r._snapshot; armed = []
    def settled():                             # v0.24: anchor() settles the book first; the swap
        out = real_snap(); armed.append(1)     # happens AFTER that, during the export itself
        return out
    def during_export(es):
        st = real(es)
        if armed:
            open(w.fixture, "ab").write(b" swapped during export")
        return st
    w.r._snapshot = settled
    w.r._replay = during_export
    why = denied(lambda: w.r.anchor())
    return verdict(why, "during the export")


@extra("R5-05", "one signing key can't be registered as two independent actors")
def r505():
    d = tempfile.mkdtemp(dir=SCRATCH)
    r = referee_mod.Referee(os.path.join(d, "ref"), POLICY)
    k = public_hex(secrets.token_bytes(32))
    why = denied(lambda: r.setup({"producer": dict(BASE_ACTORS["producer"], pub_hex=k),
                                  "skeptic": dict(BASE_ACTORS["skeptic"], pub_hex=k)}))
    return verdict(why, "more than one actor")


@extra("R6-01", "a genuine FAIL that arrives after a PASS, before the yes, kills the build")
def r601():
    w = World()
    c, _ = w.build("FIXTURE-A", flaky=("FX-1",))
    w.result(c, "FX-1"); w.result(c, "FX-2"); w.review(c); w.approve("signoff", "FIXTURE-A", c)
    late = denied(lambda: w.result(c, "FX-1", "FAIL", env="rerun"))
    again = denied(lambda: w.result(c, "FX-2", "PASS"))
    b = w.promoted()
    why = denied(lambda: w.authorize("FIXTURE-A", c))
    bad = all_ok(("the FAIL is accepted", late is None, late), ("dead build takes nothing more", bool(again), again),
                 ("no yes", bool(why) and "FX-1 FAIL" in why and w.promoted() == b, why))
    return bad or ("PASS-SIM", f"{why}")


@extra("R6-02", "a new reviewer assigned after the yes re-opens the gate and everything after it")
def r602():
    w = World(policy_edit=_chain)
    w.full_gate_a(); w.full_gate_b()
    g = w.grant("builder", "FIXTURE-D", ["build", "submit"])
    w.assign("FIXTURE-A", "inspector", "gemini_rev")
    st = w.r.state()
    dep = denied(lambda: w.use(g["grant_id"], "builder", "submit"))
    bad = all_ok(("A, B and D re-opened", {"FIXTURE-A", "FIXTURE-B", "FIXTURE-D"} <= st["stale"], st["stale"]),
                 ("D's grant revoked on record", g["grant_id"] in st["revoked"], ""),
                 ("dependent grant stopped", bool(dep) and "revoked" in dep, dep))
    return bad or ("PASS-SIM", f"A, B and D stale; D's grant revoked on record; use refused: {dep}")


@extra("R6-03", "only a person with approval authority at the gate can approve or reject there")
def r603():
    w = World()
    c, _ = w.ready_a()
    rej = denied(lambda: w.approve("helper", "FIXTURE-A", c, "reject"))
    app = denied(lambda: w.approve("helper", "FIXTURE-A", c, "approve"))
    st = w.r.state()
    ok = not st["candidates"][c].get("failed") and not any(a["by"] == "helper" for a in st["approvals"].get(("FIXTURE-A", c), []))
    good = rej and "no approval authority" in rej and app and "no approval authority" in app and ok
    return ("PASS-SIM", f"reject: {rej}; approve: {app}") if good else ("FAIL", f"{rej} / {app} / clean={ok}")


@extra("R6-04", "an art revision is the fingerprint of an art file the referee keeps; a label or a changed copy fails")
def r604():
    w = World(policy_edit=_chain); w.full_gate_a()
    g = w.grant("builder", "FIXTURE-B", ["build", "submit"])
    path = os.path.join(w.builds, "b.bin"); open(path, "wb").write(b"b build")
    n = nonce(); p = {"grant_id": g["grant_id"], "artifact_sha256": sha256_hex(b"b build"), "art_ref": "car-v1", "deps": [], "nonce": n}
    label = denied(lambda: w.r.submit_candidate("builder", g["grant_id"], path, art_ref="car-v1", nonce=n, sig=w.sig("builder", p)))
    c, _ = w.build("FIXTURE-B", art_ref="car-v1")
    w.result(c, "FX-3"); w.review(c)
    w.approve("signoff", "FIXTURE-B", c, art_ref="car-v1")
    sha = w.art_sha("car-v1")[0]
    open(os.path.join(w.r.art_store, sha), "ab").write(b" retouched")
    b = w.promoted()
    changed = denied(lambda: w.authorize("FIXTURE-B", c))
    bad = all_ok(("a bare label refused", bool(label) and "fingerprint of the art file" in label, label),
                 ("a changed art copy stops the yes", bool(changed) and "art" in changed and w.promoted() == b, changed))
    return bad or ("PASS-SIM", f"{label}; {changed}")


@extra("R6-05", "a damaged stored copy already on disk can't be reused by a new submission")
def r605():
    w = World()
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    data = b"the real build"; sha = sha256_hex(data)
    os.makedirs(w.r.store, exist_ok=True)
    open(os.path.join(w.r.store, sha), "wb").write(b"something else under that name")
    path = os.path.join(w.builds, "real.bin"); open(path, "wb").write(data)
    why = denied(lambda: w.submit("builder", g["grant_id"], path))
    return verdict(why, "damaged") if not w.r.state()["candidates"] else ("FAIL", "recorded anyway")


@extra("R6-06", "a record book missing its last line ending is refused, never glued onto")
def r606():
    w = World(); w.full_gate_a()
    raw = open(w.ledger(), "rb").read()
    open(w.ledger(), "wb").write(raw.rstrip(b"\n"))
    why = denied(lambda: w.r.worker_claim("builder", "x"))
    read = denied(lambda: w.r.state())
    board = w.r.board()
    intact = open(w.ledger(), "rb").read() == raw.rstrip(b"\n")
    good = why and "line ending" in why and read and "line ending" in read and board.startswith("REFEREE STOPPED") and intact
    return ("PASS-SIM", f"write and read both refused: {read}") if good else ("FAIL", f"{why} / {read} / {board[:60]} / unchanged={intact}")


@extra("R7-01", "no outside copy is issued while a watched file is missing")
def r701():
    d = tempfile.mkdtemp(dir=SCRATCH)
    w = World()
    r = w.mod.Referee(os.path.join(d, "ref"), w.policy_path, fixture_files=[os.path.join(d, "not-there.bin")],
                      anchor_path=os.path.join(d, "anchor.json"))
    acts = {k: attest_actor(dict(v, pub_hex=public_hex(secrets.token_bytes(32)))) for k, v in BASE_ACTORS.items()}
    r.setup(acts)
    missing = denied(lambda: r.anchor())
    d2 = tempfile.mkdtemp(dir=SCRATCH)
    r2 = w.mod.Referee(os.path.join(d2, "ref"), w.policy_path, fixture_files=[], anchor_path=os.path.join(d2, "anchor.json"))
    r2.setup({k: attest_actor(dict(v, pub_hex=public_hex(secrets.token_bytes(32)))) for k, v in BASE_ACTORS.items()})
    no_fixtures = denied(lambda: r2.anchor())
    w3 = World()                                           # genesis-only book, outside copy UNREADABLE (not absent)
    os.remove(w3.anchor_path); os.makedirs(w3.anchor_path)
    unreadable = denied(lambda: w3.r.anchor())
    bad = all_ok(("a watched file missing", bool(missing) and "missing" in missing, missing),
                 ("tests required but no held-out fixtures", bool(no_fixtures) and "no held-out fixtures" in no_fixtures, no_fixtures),
                 ("outside copy unreadable is not 'first copy'", bool(unreadable) and ("can't be read" in unreadable or "issued before" in unreadable), unreadable))
    return bad or ("PASS-SIM", f"{missing}; {no_fixtures}; {unreadable}")


@extra("R7-02", "a kept FAIL that can't be checked right now is retried, never closed")
def r702():
    w = World(); c, _ = w.build("FIXTURE-A", fails=("FX-1",))
    def crash():
        raise KeyboardInterrupt("power cut")
    w.r._test_hook_before_commit = crash
    try:
        w.result(c, "FX-1", "FAIL")
    except KeyboardInterrupt:
        pass
    ev = [n for n in os.listdir(w.r.evidence_store)][0]
    evp = os.path.join(w.r.evidence_store, ev); os.rename(evp, evp + ".away")     # the raw log is briefly unreadable
    first = denied(lambda: w.new_referee().state())
    closed = any(e["type"] == "INCIDENT" and "can't be now" in e["body"].get("what", "") for e in w.lines())
    os.rename(evp + ".away", evp)
    st = w.new_referee().state()
    ok = bool(first) and "waiting to be recorded" in first and not closed and st["candidates"][c].get("failed") == "FX-1 FAIL"
    # the kept copy ITSELF briefly unreadable
    w2 = World(); c2, _ = w2.build("FIXTURE-A", fails=("FX-1",))
    w2.r._test_hook_before_commit = crash
    try:
        w2.result(c2, "FX-1", "FAIL")
    except KeyboardInterrupt:
        pass
    r2 = w2.new_referee()
    def blocked(path):
        raise PermissionError("locked by another program")
    r2._read_kept = blocked
    first2 = denied(lambda: r2.state())
    del r2._read_kept
    st2 = r2.state()
    closed2 = any(e["type"] == "INCIDENT" and "not a valid kept record" in e["body"].get("what", "") for e in w2.lines())
    ok2 = bool(first2) and "can't be read right now" in first2 and not closed2 and st2["candidates"][c2].get("failed") == "FX-1 FAIL"
    w3 = World(); c3, _ = w3.build("FIXTURE-A", fails=("FX-1",))
    w3.r._test_hook_before_commit = crash
    try:
        w3.result(c3, "FX-1", "FAIL")
    except KeyboardInterrupt:
        pass
    os.rename(w3.fixture, w3.fixture + ".away")
    first3 = denied(lambda: w3.new_referee().state())
    os.rename(w3.fixture + ".away", w3.fixture)
    st3 = w3.new_referee().state()
    ok2 = ok2 and bool(first3) and st3["candidates"][c3].get("failed") == "FX-1 FAIL"
    return ("PASS-SIM", f"{first}; {first2}; both recorded once readable") if ok and ok2 else \
        ("FAIL", f"{first} / closed={closed} / {first2} / closed2={closed2} / {st2['candidates'][c2]}")


@extra("R7-03", "the outside-copy receipt is part of what the final yes rests on")
def r703():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    a = json.load(open(w.anchor_path))
    rp = os.path.join(w.r.anchor_store, f"{a['seq']}-{a['hash']}.json")
    w.r._test_hook_after_yes = lambda: os.rename(rp, rp + ".gone")
    why = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    os.rename(rp + ".gone", rp)
    st = w.r.state()
    ok = bool(why) and "no yes was given" in why and "outside-copy receipt" in why and "FIXTURE-A" not in st["authorized"]
    return ("PASS-SIM", why) if ok else ("FAIL", f"{why} / authorized={list(st['authorized'])}")


@extra("R10-01", "a yes whose write can't be confirmed on disk never counts, and the caller is told so")
def r1001():
    import builtins
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    real_sync, calls = w.mod.os.fsync, []
    def sync(fd):
        calls.append(fd)
        if len(calls) == 2:                       # the decision syncs fine; the yes's sync fails
            raise OSError("disk reported an error")
        real_sync(fd)
    w.mod.os.fsync = sync
    try:
        got = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    finally:
        w.mod.os.fsync = real_sync
    a_ok = bool(got) and "FIXTURE-A" not in w.new_referee().state()["authorized"]
    # same, but the book can't even be read back afterwards: ALARM, and still no yes
    w2 = World(); c2, _ = w2.ready_a(); w2.save_anchor()
    real_open, calls2, blocked = builtins.open, [], []
    def sync2(fd):
        calls2.append(fd)
        if len(calls2) == 2:
            blocked.append(1)
            raise OSError("disk reported an error")
        real_sync(fd)
    def open2(path, *a, **k):
        if blocked and os.fspath(path) == w2.ledger() and a and a[0] == "r":
            raise PermissionError("read-back unavailable")
        return real_open(path, *a, **k)
    w2.mod.os.fsync = sync2; w2.mod.open = open2
    try:
        got2 = denied(lambda: w2.r.authorize("FIXTURE-A", c2, w2.r.head()))
    finally:
        w2.mod.os.fsync = real_sync; del w2.mod.open
    b_ok = bool(got2) and got2.startswith("ALARM") and "FIXTURE-A" not in w2.new_referee().state()["authorized"]
    return ("PASS-SIM", f"{got}; {got2}") if a_ok and b_ok else ("FAIL", f"{got} / {got2}")


@extra("R10-02", "a crash right after the yes line is written leaves no yes; the next call voids it")
def r1002():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    def cut():
        raise KeyboardInterrupt("power cut")
    w.r._test_hook_after_yes = cut
    try:
        w.r.authorize("FIXTURE-A", c, w.r.head()); crashed = False
    except KeyboardInterrupt:
        crashed = True
    st = w.new_referee().state()
    ok = crashed and "FIXTURE-A" not in st["authorized"] and w.lines()[-1]["type"] == "VOID" \
        and st["candidates"][c]["closed"] is None
    return ("PASS-SIM", "crash after the yes line: not authorized on restart; the unconfirmed yes was voided") if ok \
        else ("FAIL", f"crashed={crashed} authorized={list(st['authorized'])} last={w.lines()[-1]['type']}")


@extra("R10-03", "a submission cut off by a crash after its grant ran out supersedes nothing")
def r1003():
    w = World()
    g = w.grant("builder", "FIXTURE-A", ["submit"], ttl_s=60)
    first = os.path.join(w.builds, "first.bin"); open(first, "wb").write(b"first")
    old = w.submit("builder", g["grant_id"], first)
    second = os.path.join(w.builds, "second.bin"); open(second, "wb").write(b"second")
    def cut():
        w.clock.t = g["expires"] + 1
        raise KeyboardInterrupt("power cut")
    w.r._test_hook_after_grant_write = cut
    try:
        w.submit("builder", g["grant_id"], second); crashed = False
    except KeyboardInterrupt:
        crashed = True
    st = w.new_referee().state()
    ok = crashed and st["candidates"][old]["closed"] is None and len(st["candidates"]) == 1
    return ("PASS-SIM", "the older build stays open; the cut-off submission never counted") if ok \
        else ("FAIL", f"crashed={crashed} old={st['candidates'][old]['closed']}")


@extra("R10-04", "a re-signed assignment after the yes (even of the same reviewer) re-opens the gate")
def r1004():
    w = World(); c, _ = w.full_gate_a()
    w.assign("FIXTURE-A", "inspector", "producer")
    st = w.new_referee().state()
    why = denied(lambda: w.grant("builder", "FIXTURE-B", ["build"]))
    ok = "FIXTURE-A" in st["stale"] and bool(why)
    return ("PASS-SIM", f"A stale; dependent grant refused: {why}") if ok else ("FAIL", f"stale={st['stale']} why={why}")


@extra("R10-05", "a kept FAIL waits (never closed) while the runner program can't be read")
def r1005():
    import builtins
    w = World(); c, _ = w.build("FIXTURE-A", fails=("FX-1",))
    def cut():
        raise KeyboardInterrupt
    w.r._test_hook_before_commit = cut
    try:
        w.result(c, "FX-1", "FAIL")
    except KeyboardInterrupt:
        pass
    r = w.new_referee(); real_open = builtins.open
    def open2(path, *a, **k):
        if os.fspath(path) == r.runner_file and sys._getframe(1).f_code.co_name == "_runner_sha":
            raise PermissionError("runner program locked for a moment")      # only inside the evidence check
        return real_open(path, *a, **k)
    w.mod.open = open2
    try:
        during = denied(r.state)
    finally:
        del w.mod.open
    after = w.new_referee().state()["candidates"][c]["failed"]
    ok = bool(during) and "runner program can't be read right now" in during and after == "FX-1 FAIL"
    return ("PASS-SIM", f"{during}; recorded once readable") if ok else ("FAIL", f"during={during} after={after}")


@extra("R10-06", "an unreadable input or a garbled book at the final check is a NO, never a crash or a match")
def r1006():
    import builtins
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    def garble():
        with open(w.ledger(), "ab") as f:
            f.write(bytes([255, 10]))
    w.r._test_hook_after_yes = garble
    try:
        g1 = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    except Exception as e:
        g1 = None; crash = e
    w2 = World(); c2, _ = w2.ready_a(); w2.save_anchor()
    ap = [e["body"] for e in w2.lines() if e["type"] == "APPROVAL"][0]
    kp = w2.r._receipt_path("APPROVAL", ap); real_open = builtins.open; armed = []
    def open2(path, *a, **k):
        if armed and os.fspath(path) == kp and sys._getframe(1).f_code.co_name == "fp":
            raise PermissionError("kept copy locked for a moment")      # only at the final comparison
        return real_open(path, *a, **k)
    undo_trap = _sync_trap(w2, 4, lambda: armed.append(1))   # DECIDING, AUTHORIZED, marker, DONE
    w2.mod.open = open2
    try:
        g2 = denied(lambda: w2.r.authorize("FIXTURE-A", c2, w2.r.head()))
    finally:
        del w2.mod.open; undo_trap()
    g2 = g2 if (g2 and "being confirmed" in g2 and "unreadable" in g2) else None   # refused AFTER the DONE line
    ok = bool(g1) and bool(g2) and "FIXTURE-A" not in w2.r.state()["authorized"]
    return ("PASS-SIM", f"{g1}; {g2}") if ok else ("FAIL", f"{g1} / {g2}")


def _sync_trap(w, n, effect):
    """Run effect() on the n-th disk sync of the running referee copy (then sync for real)."""
    real, calls = w.mod.os.fsync, []
    def sync(fd):
        calls.append(fd)
        if len(calls) == n:
            effect()
        real(fd)
    w.mod.os.fsync = sync
    return lambda: setattr(w.mod.os, "fsync", real)


@extra("R11-01", "a disk error while the DONE line is written, with the book unreadable for a while: never a yes")
def r1101():
    import builtins
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    real_open, blocked = builtins.open, []
    def fail():
        blocked.append(1)
        raise OSError("disk reported an error")
    def open2(path, *a, **k):
        if blocked and os.fspath(path) == w.ledger() and a and a[0] == "r":
            raise PermissionError("read-back unavailable")
        return real_open(path, *a, **k)
    w.r._test_hook_after_yes = lambda: setattr(w.r, "_test_hook_fsync", fail)   # the DONE line's sync fails
    w.mod.open = open2
    try:
        got = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    finally:
        del w.mod.open
    st = w.new_referee().state()                              # reads work again
    ok = bool(got) and got.startswith("ALARM") and "FIXTURE-A" not in st["authorized"] \
        and st["candidates"][c]["closed"] is None and not w.r._marker_open()
    return ("PASS-SIM", f"{got}; once readable, the unfinished yes was voided") if ok else \
        ("FAIL", f"{got} / authorized={list(st['authorized'])} / closed={st['candidates'][c]['closed']}")


@extra("R11-02", "a grant that runs out while the DONE line is being written: the step does not count")
def r1102():
    w = World()
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"], ttl_s=60)
    p0 = os.path.join(w.builds, "first.bin"); open(p0, "wb").write(b"first")
    old = w.submit("builder", g["grant_id"], p0)
    p1 = os.path.join(w.builds, "second.bin"); open(p1, "wb").write(b"second")
    undo = _sync_trap(w, 3, lambda: setattr(w.clock, "t", g["expires"] + 1))   # CANDIDATE, marker, DONE
    try:
        sub = denied(lambda: w.submit("builder", g["grant_id"], p1))
    finally:
        undo()
    st = w.new_referee().state()
    sub_ok = bool(sub) and "expired" in sub and st["candidates"][old]["closed"] is None \
        and all(str(cc.get("closed", "")).startswith("void") for k, cc in st["candidates"].items() if k != old)
    w2 = World(); g2 = w2.grant("builder", "FIXTURE-A", ["build"], ttl_s=60)
    undo = _sync_trap(w2, 3, lambda: setattr(w2.clock, "t", g2["expires"] + 1))   # GRANT_USE, marker, DONE
    try:
        use = denied(lambda: w2.use(g2["grant_id"], "builder", "build"))
    finally:
        undo()
    use_ok = bool(use) and "expired" in use and not w2.new_referee().state()["grant_uses"]
    return ("PASS-SIM", f"submission: {sub}; use: {use}") if sub_ok and use_ok else ("FAIL", f"{sub} / {use}")


@extra("R11-03", "the kept approval copy vanishing while the DONE line is written: the yes is withdrawn")
def r1103():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    ap = [e["body"] for e in w.lines() if e["type"] == "APPROVAL"][0]
    kp = w.r._receipt_path("APPROVAL", ap)
    undo = _sync_trap(w, 4, lambda: os.rename(kp, kp + ".gone"))          # DECIDING, AUTHORIZED, marker, DONE
    try:
        got = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    finally:
        undo()
    os.rename(kp + ".gone", kp)
    st = w.new_referee().state()
    ok = bool(got) and "kept approval" in got and "FIXTURE-A" not in st["authorized"] and len(w.incidents("being confirmed")) == 1
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got} / authorized={list(st['authorized'])}")


@extra("R11-04", "a passing alarm right after a crash never jams the book: the unconfirmed record is voided first")
def r1104():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    def cut():
        raise KeyboardInterrupt("power cut")
    w.r._test_hook_after_yes = cut
    try:
        w.r.authorize("FIXTURE-A", c, w.r.head())
    except KeyboardInterrupt:
        pass
    ap = [e["body"] for e in w.lines() if e["type"] == "APPROVAL"][0]
    kp = w.r._receipt_path("APPROVAL", ap)
    os.rename(kp, kp + ".gone")
    first = denied(lambda: w.new_referee().state())                    # the alarm on restart
    os.rename(kp + ".gone", kp)
    try:
        st = w.new_referee().state(); after = None
    except Exception as e:
        st, after = None, str(e)
    types = [e["type"] for e in w.lines()]
    i = types.index("AUTHORIZED")
    ok = bool(first) and after is None and types[i + 1] == "VOID" and "FIXTURE-A" not in st["authorized"]
    return ("PASS-SIM", f"{first}; once the file was back the book read cleanly, no yes") if ok else ("FAIL", f"{first} / {after} / {types[i:i + 3]}")


@extra("R11-05", "a crash after the DONE line, before the last check finished: the yes is withdrawn on restart")
def r1105():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    real = w.r._moved; n = []
    def moved(*a, **k):
        n.append(1)
        if len(n) == 2:                                     # the comparison AFTER the DONE line
            raise KeyboardInterrupt("power cut")
        return real(*a, **k)
    w.r._moved = moved
    try:
        w.r.authorize("FIXTURE-A", c, w.r.head()); crashed = False
    except KeyboardInterrupt:
        crashed = True
    yes_seq = [e["seq"] for e in w.lines() if e["type"] == "AUTHORIZED"][-1]
    done_on_disk = any(e["type"] == "DONE" and e["body"]["target_seq"] == yes_seq for e in w.lines())
    st = w.new_referee().state()
    last = w.lines()[-1]
    ok = crashed and done_on_disk and "FIXTURE-A" not in st["authorized"] and last["type"] == "VOID" \
        and last["body"]["target_seq"] == yes_seq and st["candidates"][c]["closed"] is None
    return ("PASS-SIM", "DONE was on disk, the last check never finished: voided on restart") if ok else \
        ("FAIL", f"crashed={crashed} done={done_on_disk} authorized={list(st['authorized'])}")



def _cut_after_done(w, c):
    """Authorize, and cut the power after the DONE line, before the last check finishes."""
    real = w.r._moved; n = []
    def moved(*a, **k):
        n.append(1)
        if len(n) == 2:
            raise KeyboardInterrupt("power cut")
        return real(*a, **k)
    w.r._moved = moved
    try:
        w.r.authorize("FIXTURE-A", c, w.r.head())
    except KeyboardInterrupt:
        pass
    del w.r._moved


@extra("R12-01", "a confirmation marker torn by a crash while it was written never stops the book")
def r1201():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    real_replace = w.mod.os.replace
    def cut():
        raise KeyboardInterrupt("power cut")                  # during the marker side file's own sync
    undo = _sync_trap(w, 3, cut)                              # DECIDING, AUTHORIZED, marker side file
    try:
        w.r.authorize("FIXTURE-A", c, w.r.head())
    except KeyboardInterrupt:
        pass
    undo()
    published = w.r._marker_open()
    try:
        st = w.new_referee().state(); why = None
    except Exception as e:
        st, why = None, str(e)
    ok = why is None and not published and "FIXTURE-A" not in st["authorized"] and w.lines()[-1]["type"] == "VOID"
    return ("PASS-SIM", "cut during the marker's own sync: never published; the unconfirmed yes voided") if ok else ("FAIL", f"{why} / published={published}")


@extra("R12-02", "no outside copy is issued over an unfinished confirmation (v0.24: anchor() settles it first)")
def r1202():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    _cut_after_done(w, c)
    unfinished_before = w.r._marker_unfinished(w.r._read(skip_anchor=True))
    a = w.r.anchor()                                                   # settles it, THEN exports
    settled = not w.r._marker_unfinished(w.r._read(skip_anchor=True))
    st = w.new_referee().state()
    ok = unfinished_before and settled and a["hash"] == w.lines()[-1]["hash"] and "FIXTURE-A" not in st["authorized"]
    return ("PASS-SIM", "the cut-off confirmation was settled before the outside copy was issued; the copy is at "
                        "the settled head") if ok \
        else ("FAIL", f"before={unfinished_before} settled={settled} head_ok={a['hash'] == w.lines()[-1]['hash']}")


@extra("R12-03", "a passing alarm after the DONE line: the yes is voided first and the build goes back to open")
def r1203():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    _cut_after_done(w, c)
    ap = [e["body"] for e in w.lines() if e["type"] == "APPROVAL"][0]
    kp = w.r._receipt_path("APPROVAL", ap)
    os.rename(kp, kp + ".gone")
    first = denied(lambda: w.new_referee().state())
    os.rename(kp + ".gone", kp)
    st = w.new_referee().state()
    types = [e["type"] for e in w.lines()]
    i = len(types) - 1 - types[::-1].index("DONE")
    ok = bool(first) and types[i + 1] == "VOID" and "FIXTURE-A" not in st["authorized"] and st["candidates"][c]["closed"] is None
    return ("PASS-SIM", f"{first}; VOID before the incident; build open again") if ok else ("FAIL", f"{types[i:i + 3]} / {st['candidates'][c]['closed']}")


@extra("R12-04", "a grant use whose book can't be read back at the last check: refused, and it never counts")
def r1204():
    import builtins
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build"])
    real_open, blocked = builtins.open, []
    def open2(path, *a, **k):
        if blocked and os.fspath(path) == w.ledger() and a and a[0] in ("r", "r+"):
            raise PermissionError("record book unavailable for a moment")
        return real_open(path, *a, **k)
    undo = _sync_trap(w, 3, lambda: blocked.append(1))                  # from the DONE line's sync on
    w.mod.open = open2
    try:
        got = denied(lambda: w.use(g["grant_id"], "builder", "build"))
    finally:
        del w.mod.open; undo()
    st = w.new_referee().state()
    ok = bool(got) and not st["grant_uses"]
    return ("PASS-SIM", f"{got}; not counted once readable") if ok else ("FAIL", f"{got} / uses={len(st['grant_uses'])}")



@extra("R12-05", "a grant that runs out while the confirmation marker is removed: the step does not count")
def r1205():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build", "submit"], ttl_s=60)
    p0 = os.path.join(w.builds, "first.bin"); open(p0, "wb").write(b"first")
    old = w.submit("builder", g["grant_id"], p0)
    p1 = os.path.join(w.builds, "second.bin"); open(p1, "wb").write(b"second")
    w.r._test_hook_after_marker = lambda: setattr(w.clock, "t", g["expires"] + 1)
    sub = denied(lambda: w.submit("builder", g["grant_id"], p1))
    st = w.new_referee().state()
    ok = bool(sub) and "expired" in sub and st["candidates"][old]["closed"] is None and not w.r._marker_open()
    return ("PASS-SIM", sub) if ok else ("FAIL", f"{sub} / old={st['candidates'][old]['closed']}")


@extra("R12-06", "the guard: a withdrawal whose disk sync failed is redone after a power cut")
def r1206():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build"], ttl_s=60)
    before = open(w.ledger(), "rb").read()
    def expire_then_fail_next():
        w.clock.t = g["expires"] + 1                      # runs out while DONE is written...
        def fail():
            raise OSError("disk reported an error")       # ...and the withdrawal's own sync fails
        w.r._test_hook_fsync = fail
    undo = _sync_trap(w, 3, expire_then_fail_next)        # GRANT_USE, marker, DONE
    try:
        got = denied(lambda: w.use(g["grant_id"], "builder", "build"))
    finally:
        undo()
    marker_kept = w.r._marker_open()
    lines = open(w.ledger(), "rb").read().split(b"\n")
    open(w.ledger(), "wb").write(b"\n".join(lines[:-2]) + b"\n")   # the power cut: the unsynced withdrawal is lost
    st = w.new_referee().state()                          # restart: re-verify
    ok = bool(got) and marker_kept and not st["grant_uses"] and not w.r._marker_open()
    return ("PASS-SIM", f"{got}; after the power cut the use was withdrawn again") if ok else \
        ("FAIL", f"{got} / marker_kept={marker_kept} / uses={len(st['grant_uses'])}")



@extra("R13-01", "the guard holds when recovery's own withdrawal can't be synced and the power is then cut")
def r1301():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build"], ttl_s=60)
    def expire_then_fail_next():
        w.clock.t = g["expires"] + 1
        w.r._test_hook_fsync = lambda: (_ for _ in ()).throw(OSError("disk reported an error"))
    undo = _sync_trap(w, 3, expire_then_fail_next)
    try:
        denied(lambda: w.use(g["grant_id"], "builder", "build"))
    finally:
        undo()
    def drop_last():
        lines = open(w.ledger(), "rb").read().split(b"\n")
        open(w.ledger(), "wb").write(b"\n".join(lines[:-2]) + b"\n")
    drop_last()                                           # first power cut: the withdrawal is lost
    r = w.new_referee()
    r._test_hook_fsync = lambda: (_ for _ in ()).throw(OSError("disk reported an error"))
    first = denied(r.state)                               # recovery's own withdrawal can't be synced
    kept = w.r._marker_open()
    drop_last()                                           # second power cut: that withdrawal is lost too
    st = w.new_referee().state()
    ok = bool(first) and kept and not st["grant_uses"] and not w.r._marker_open()
    return ("PASS-SIM", f"{first}; after the second power cut the use was withdrawn again") if ok else \
        ("FAIL", f"{first} / kept={kept} / uses={len(st['grant_uses'])}")


@extra("R13-02", "a half-finished submission whose stored build was then lost never blocks the book")
def r1302():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    p1 = os.path.join(w.builds, "cut.bin"); open(p1, "wb").write(b"cut off")
    def cut():
        raise KeyboardInterrupt("power cut")
    w.r._test_hook_after_grant_write = cut
    try:
        w.submit("builder", g["grant_id"], p1)
    except KeyboardInterrupt:
        pass
    os.remove(os.path.join(w.r.store, sha256_hex(b"cut off")))
    try:
        st = w.new_referee().state(); why = None
    except Exception as e:
        st, why = None, str(e)
    ok = why is None and not st["candidates"]
    return ("PASS-SIM", "voided on restart; the book reads without the lost build") if ok else ("FAIL", f"{why}")


@extra("R13-03", "a downstream grant use rests on its prerequisite's kept evidence too")
def r1303():
    w = World(); ca, _ = w.full_gate_a()
    g = w.grant("builder", "FIXTURE-B", ["build"])
    ap = [e["body"] for e in w.lines() if e["type"] == "APPROVAL"][0]
    kp = w.r._receipt_path("APPROVAL", ap)
    undo = _sync_trap(w, 3, lambda: os.rename(kp, kp + ".gone"))      # GRANT_USE, marker, DONE
    try:
        got = denied(lambda: w.use(g["grant_id"], "builder", "build"))
    finally:
        undo()
    os.rename(kp + ".gone", kp)
    st = w.new_referee().state()
    ok = bool(got) and ("FIXTURE-A kept approval" in got or "(unreadable)" in got or "unreadable: FIXTURE-A" in got) and "being confirmed" in got and not st["grant_uses"]
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got} / uses={len(st['grant_uses'])}")



@extra("R14-01", "recovery never clears the marker while its withdrawal is readable but not synced")
def r1401():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build"], ttl_s=60)
    def expire_then_fail_next():
        w.clock.t = g["expires"] + 1
        w.r._test_hook_fsync = lambda: (_ for _ in ()).throw(OSError("disk reported an error"))
    undo = _sync_trap(w, 3, expire_then_fail_next)
    try:
        denied(lambda: w.use(g["grant_id"], "builder", "build"))
    finally:
        undo()
    r = w.new_referee()                                     # the unsynced VOID is still readable...
    r._test_hook_fsync = lambda: (_ for _ in ()).throw(OSError("disk reported an error"))
    first = denied(r.state)                                  # ...and the book's sync fails again
    kept = w.r._marker_open()
    lines = open(w.ledger(), "rb").read().split(b"\n")
    open(w.ledger(), "wb").write(b"\n".join(l for l in lines if b'"VOID"' not in l))   # power cut: the VOID is lost
    st = w.new_referee().state()
    ok = bool(first) and kept and not st["grant_uses"]
    return ("PASS-SIM", f"{first}; marker kept; after the power cut the use was withdrawn again") if ok else \
        ("FAIL", f"{first} / kept={kept} / uses={len(st['grant_uses'])}")


@extra("R14-02", "a damaged marker with a DONE in the book: the newest confirmation is withdrawn, never counted")
def r1402():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    _cut_after_done(w, c)
    open(w.r._marker_path(), "w").write("{garbage")
    st = w.new_referee().state()
    st2 = w.new_referee().state()
    ok = "FIXTURE-A" not in st["authorized"] and "FIXTURE-A" not in st2["authorized"] and not w.r._marker_open()
    return ("PASS-SIM", "damaged marker: the newest confirmation was withdrawn") if ok else ("FAIL", f"{list(st['authorized'])}")


@extra("R14-03", "a submission cut off after its DONE line whose new build was then lost: recovery works, the earlier build stays open")
def r1403():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    p0 = os.path.join(w.builds, "first.bin"); open(p0, "wb").write(b"first")
    old = w.submit("builder", g["grant_id"], p0)
    p1 = os.path.join(w.builds, "second.bin"); open(p1, "wb").write(b"second")
    real = w.r._moved; n = []
    def moved(*a, **k):
        n.append(1)
        if len(n) == 2:
            raise KeyboardInterrupt("power cut")
        return real(*a, **k)
    w.r._moved = moved
    try:
        w.submit("builder", g["grant_id"], p1)
    except KeyboardInterrupt:
        pass
    os.remove(os.path.join(w.r.store, sha256_hex(b"second")))
    try:
        st = w.new_referee().state(); why = None
    except Exception as e:
        st, why = None, str(e)
    ok = why is None and st["candidates"][old]["closed"] is None \
        and all(str(cc.get("closed", "")).startswith("void") for k, cc in st["candidates"].items() if k != old)
    return ("PASS-SIM", "recovered without the lost build; the earlier build is open") if ok else ("FAIL", f"{why}")


@extra("R14-04", "downstream work refused when a prerequisite's raw log or kept copy is already missing")
def r1404():
    w = World(); ca, _ = w.full_gate_a()
    g = w.grant("builder", "FIXTURE-B", ["build"])
    r = [e["body"] for e in w.lines() if e["type"] == "RESULT"][0]
    lp = os.path.join(w.r.evidence_store, r["evidence_sha256"])
    real = w.r._inputs
    def gone_then_inputs(*a, **k):                        # it disappears right before the first fingerprint
        if os.path.exists(lp):
            os.rename(lp, lp + ".gone")
        return real(*a, **k)
    w.r._inputs = gone_then_inputs
    try:
        got = denied(lambda: w.use(g["grant_id"], "builder", "build"))
    finally:
        del w.r._inputs
    os.rename(lp + ".gone", lp)
    st = w.new_referee().state()
    ok = bool(got) and "raw log" in got and not st["grant_uses"]
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got}")


def _during_final_sync(w, effect):
    """Run effect() while the book is forced to disk after DONE (before the last checks)."""
    real = w.r._sync_book; n = []
    def sync():
        n.append(1)
        if len(n) == 1:
            effect()
        return real()
    w.r._sync_book = sync
    return lambda: w.r.__dict__.pop("_sync_book", None)


@extra("R15-01", "a grant that runs out during confirmation, whose withdrawal can't be written: never counted later")
def r1501():
    import builtins
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build"], ttl_s=60)
    real_open, blocked = builtins.open, []
    def open2(path, *a, **k):
        if blocked and os.fspath(path) == w.ledger() and a and a[0] == "r+":
            raise PermissionError("record book can't be written right now")
        return real_open(path, *a, **k)
    undo = _during_final_sync(w, lambda: (setattr(w.clock, "t", g["expires"] + 1), blocked.append(1)))
    w.mod.open = open2
    try:
        got = denied(lambda: w.use(g["grant_id"], "builder", "build"))
    finally:
        del w.mod.open; undo()
    kept = w.r._marker_open() or not os.path.exists(w.r._marker_path())   # OPEN, or none: both = unfinished
    st = w.new_referee().state()
    ok = bool(got) and kept and not st["grant_uses"] and not w.r._marker_open()
    return ("PASS-SIM", f"{got}; marker kept; the use was withdrawn on the next read") if ok else \
        ("FAIL", f"{got} / kept={kept} / uses={len(st['grant_uses'])}")


@extra("R15-02", "an approval that disappears, or a grant that runs out, while the book is forced to disk: NO")
def r1502():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    ap = [e["body"] for e in w.lines() if e["type"] == "APPROVAL"][0]
    path = w.r._receipt_path("APPROVAL", dict(ap))
    undo = _during_final_sync(w, lambda: os.rename(path, path + ".gone"))
    try:
        a = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    finally:
        undo()
    os.rename(path + ".gone", path)
    st = w.new_referee().state()
    w2 = World(); g = w2.grant("builder", "FIXTURE-A", ["build"], ttl_s=60)
    undo = _during_final_sync(w2, lambda: setattr(w2.clock, "t", g["expires"] + 1))
    try:
        b = denied(lambda: w2.use(g["grant_id"], "builder", "build"))
    finally:
        undo()
    st2 = w2.new_referee().state()
    ok = bool(a) and "FIXTURE-A" not in st["authorized"] and bool(b) and "expired" in b and not st2["grant_uses"]
    return ("PASS-SIM", f"{a}; {b}") if ok else ("FAIL", f"{a} / {b}")


@extra("R15-03", "a readable marker that names an older record: the newest confirmation is withdrawn")
def r1503():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    _cut_after_done(w, c)
    old = [e for e in w.lines() if e["type"] == "CANDIDATE"][0]
    open(w.r._marker_path(), "w").write(json.dumps({"seq": old["seq"], "hash": old["hash"]}))
    st = w.new_referee().state()
    ok = "FIXTURE-A" not in st["authorized"] and st["candidates"][c]["closed"] is None and not w.r._marker_open()
    return ("PASS-SIM", "wrong marker: the unfinished yes was withdrawn; the older build stays open") if ok else \
        ("FAIL", f"auth={list(st['authorized'])} / closed={st['candidates'][c]['closed']}")


@extra("R15-04", "an incident between a submission's DONE and its VOID: recovery works without the lost build")
def r1504():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    p0 = os.path.join(w.builds, "first.bin"); open(p0, "wb").write(b"first")
    old = w.submit("builder", g["grant_id"], p0)
    p1 = os.path.join(w.builds, "second.bin"); open(p1, "wb").write(b"second")
    real = w.r._moved; n = []
    def moved(*a, **k):
        n.append(1)
        if len(n) == 2:
            raise KeyboardInterrupt("power cut")
        return real(*a, **k)
    w.r._moved = moved
    try:
        w.submit("builder", g["grant_id"], p1)
    except KeyboardInterrupt:
        pass
    del w.r._moved
    es = w.r._verify_text(open(w.ledger(), encoding="utf-8", newline="").read(), w.r._key())
    w.r._commit("INCIDENT", {"what": "ALARM: test alarm after DONE"}, es)   # the alarm path wrote first
    open(w.r._marker_path(), "w").write("{garbage")
    os.remove(os.path.join(w.r.store, sha256_hex(b"second")))
    try:
        st = w.new_referee().state(); st2 = w.new_referee().state(); why = None
    except Exception as e:
        st, why = None, str(e)
    ok = why is None and st["candidates"][old]["closed"] is None and st2["candidates"][old]["closed"] is None \
        and all(str(cc.get("closed", "")).startswith("void") for k, cc in st["candidates"].items() if k != old)
    return ("PASS-SIM", "recovered past the incident without the lost build; the earlier build is open") if ok else ("FAIL", f"{why}")


@extra("R15-05", "prerequisite evidence that changes (not just disappears): downstream use and downstream yes refused")
def r1505():
    w = World(); ca, _ = w.full_gate_a()
    r = [e["body"] for e in w.lines() if e["type"] == "RESULT"][0]
    lp = os.path.join(w.r.evidence_store, r["evidence_sha256"])
    good = open(lp, "rb").read()
    g = w.grant("builder", "FIXTURE-B", ["build"])
    real = w.r._inputs
    def edited_then_inputs(*a, **k):                      # edited right before the first fingerprint
        open(lp, "wb").write(good + b" edited")
        return real(*a, **k)
    w.r._inputs = edited_then_inputs
    try:
        u = denied(lambda: w.use(g["grant_id"], "builder", "build"))
    finally:
        del w.r._inputs
    open(lp, "wb").write(good)
    uses = len(w.new_referee().state()["grant_uses"])  
    cb, _ = w.build("FIXTURE-B", "b", art_ref="car-v1")
    w.result(cb, "FX-3"); w.review(cb)
    w.approve("signoff", "FIXTURE-B", cb, art_ref="car-v1")
    w.save_anchor()
    undo = _during_final_sync(w, lambda: open(lp, "wb").write(good + b" edited"))
    try:
        y = denied(lambda: w.r.authorize("FIXTURE-B", cb, w.r.head()))
    finally:
        undo()
    open(lp, "wb").write(good)
    st = w.new_referee().state()
    ok = bool(u) and "does not match" in u and uses == 0 and bool(y) and "FIXTURE-B" not in st["authorized"]
    return ("PASS-SIM", f"{u}; {y}") if ok else ("FAIL", f"{u} / uses={uses} / {y}")


@extra("R15-06", "two watched files with the same name: a change to either one is caught")
def r1506():
    w = World()
    dirs = [os.path.join(w.d, "one"), os.path.join(w.d, "two")]
    twins = []
    for d in dirs:
        os.makedirs(d); t = os.path.join(d, "referee.py"); open(t, "wb").write(b"same name " + d.encode()); twins.append(t)
    r = w.mod.Referee(os.path.join(w.d, "ref2"), w.policy_path, now=w.clock, watch_files=twins)
    before = r._inputs({}, "NOTE", {})
    open(twins[0], "ab").write(b" changed")              # the EARLIER of the two
    after = r._inputs({}, "NOTE", {})
    moved = sorted(k for k in set(before) | set(after) if before.get(k) != after.get(k))
    kept = sum(1 for k in before if k.startswith("program ") and k.endswith("referee.py"))
    ok = kept == 2 and len(moved) == 1
    return ("PASS-SIM", f"both kept apart; the change was seen ({moved[0] if moved else ''})") if ok else \
        ("FAIL", f"kept={kept} / moved={moved}")

def _nth_call(obj, name, n, effect):
    """Run effect() at the start of the n-th call of obj.name (then the real call)."""
    real = getattr(obj, name); calls = []
    def wrapped(*a, **k):
        calls.append(1)
        if len(calls) == n:
            effect()
        return real(*a, **k)
    setattr(obj, name, wrapped)
    return lambda: obj.__dict__.pop(name, None)


def _use_direct(w, g, action="build"):
    """The grant-use call itself (no outside-copy refresh after it)."""
    n = nonce(); p = {"grant_id": g["grant_id"], "action": action, "nonce": n}
    return w.r.use_grant(g["grant_id"], "builder", action, n, w.sig("builder", p))


@extra("R16-01", "a wrong marker naming the previous step while a newer step waits: recovery writes nothing invalid")
def r1601():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build"])
    w.use(g["grant_id"], "builder", "build")
    first = [e for e in w.lines() if e["type"] == "GRANT_USE"][0]
    undo = _sync_trap(w, 2, lambda: (_ for _ in ()).throw(KeyboardInterrupt("power cut")))   # GRANT_USE, marker
    try:
        _use_direct(w, g)
    except KeyboardInterrupt:
        pass
    finally:
        undo()
    open(w.r._marker_path(), "w").write(json.dumps({"seq": first["seq"], "hash": first["hash"]}))
    try:
        st = w.new_referee().state(); st2 = w.new_referee().state(); why = None
    except Exception as e:
        st, why = None, str(e)
    ok = why is None and len(st["grant_uses"]) == 1 and len(st2["grant_uses"]) == 1 \
        and not any(e["type"] == "VOID" and e["body"].get("target_seq") == first["seq"] for e in w.lines())
    return ("PASS-SIM", "the finished step kept, the newer waiting step never counted, the book reads cleanly") if ok \
        else ("FAIL", f"{why}")


@extra("R16-02", "the confirmation marker disappears before the last checks: NO, and never counted after a restart")
def r1602():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build"])
    undo = _during_final_sync(w, lambda: os.remove(w.r._marker_path()))
    try:
        got = denied(lambda: _use_direct(w, g))
    finally:
        undo()
    st = w.new_referee().state()
    ok = bool(got) and "confirmation marker" in got and not st["grant_uses"]
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got} / uses={len(st['grant_uses'])}")


@extra("R16-03", "an approval lost while the last comparison reads the record book: the yes is withdrawn")
def r1603():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    ap = [e["body"] for e in w.lines() if e["type"] == "APPROVAL"][0]
    path = w.r._receipt_path("APPROVAL", dict(ap))
    undo = _nth_call(w.r, "_book_matches", 3, lambda: os.rename(path, path + ".gone"))   # decision, write, last check
    try:
        got = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    finally:
        undo()
    os.rename(path + ".gone", path)
    st = w.new_referee().state()
    ok = bool(got) and "FIXTURE-A" not in st["authorized"]
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got} / authorized={list(st['authorized'])}")


@extra("R16-04", "an approval receipt missing before the first fingerprint is never a starting point")
def r1604():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    ap = [e["body"] for e in w.lines() if e["type"] == "APPROVAL"][0]
    path = w.r._receipt_path("APPROVAL", dict(ap))
    undo = _nth_call(w.r, "_inputs", 3, lambda: os.rename(path, path + ".gone"))   # the yes write's first fingerprint
    try:
        got = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    finally:
        undo()
    yes = w.promoted()
    os.rename(path + ".gone", path)
    st = w.new_referee().state()
    ok = bool(got) and "missing" in got and yes == 0 and "FIXTURE-A" not in st["authorized"]
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got} / yes={yes}")


@extra("R16-05", "a prerequisite's stored build lost during a downstream confirmation: NO")
def r1605():
    w = World(); ca, _ = w.full_gate_a()
    a = [e["body"] for e in w.lines() if e["type"] == "AUTHORIZED"][0]
    bp = os.path.join(w.r.store, a["artifact_sha256"])
    g = w.grant("builder", "FIXTURE-B", ["build"])
    undo = _during_final_sync(w, lambda: os.rename(bp, bp + ".gone"))
    try:
        got = denied(lambda: _use_direct(w, g))
    finally:
        undo()
    os.rename(bp + ".gone", bp)
    st = w.new_referee().state()
    ok = bool(got) and "stored build" in got and not st["grant_uses"]
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got} / uses={len(st['grant_uses'])}")


@extra("R16-06", "a watched file changed just after the outside-copy check is never a starting point")
def r1606():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build"])
    good = open(w.fixture, "rb").read()
    undo = _nth_call(w.r, "_replay", 2, lambda: open(w.fixture, "ab").write(b"edited\n"))   # snapshot, then the write's own
    try:
        got = denied(lambda: _use_direct(w, g))
    finally:
        undo()
    open(w.fixture, "wb").write(good)
    st = w.new_referee().state()
    ok = bool(got) and "program files" in got and not st["grant_uses"]
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got} / uses={len(st['grant_uses'])}")


@extra("R16-07", "raw logs and stored builds are forced to disk before the records that rest on them")
def r1607():
    w = World()
    seen, names = [], {}
    real_open, real_sync = w.mod.__dict__.get("open", open), w.mod.os.fsync
    def open2(path, *a, **k):
        f = real_open(path, *a, **k)
        try:
            names[f.fileno()] = os.path.abspath(os.fspath(path))
        except Exception:
            pass
        return f
    def sync2(fd):
        seen.append(names.get(fd, "?"))
        return real_sync(fd)
    w.mod.open = open2; w.mod.os.fsync = sync2
    try:
        c, _ = w.build("FIXTURE-A", "d")
        w.result(c, "FX-1")
    finally:
        del w.mod.open; w.mod.os.fsync = real_sync
    led = os.path.abspath(w.ledger())
    cand = [e["body"] for e in w.lines() if e["type"] == "CANDIDATE"][-1]
    res = [e["body"] for e in w.lines() if e["type"] == "RESULT"][-1]
    bpath = os.path.abspath(os.path.join(w.r.store, cand["artifact_sha256"]))
    epath = os.path.abspath(os.path.join(w.r.evidence_store, res["evidence_sha256"]))
    def before_next_ledger(p):
        if p not in seen:
            return False
        i = seen.index(p)
        return led in seen[i + 1:]
    ok = before_next_ledger(bpath) and before_next_ledger(epath)
    return ("PASS-SIM", "build copy and raw log synced before their records") if ok else \
        ("FAIL", f"build synced={bpath in seen} / log synced={epath in seen}")


def _fake_secrets():
    """Secret-SHAPED test strings, built at run time (none is a real key)."""
    return {"api key": "sk-" + "T3st" * 6, "private key": "-----BEGIN " + "PRIVATE KEY-----",
            "password": "pass" + "word=" + "NotReal" * 2}


@extra("SEC-01", "a raw log holding a password or key is refused whole and never kept")
def sec01():
    w = World(); c, _ = w.build("FIXTURE-A", "s")
    out = []
    for kind, fake in _fake_secrets().items():
        lp = w.write_log(c, "FX-1", "PASS", extra=f"debug: {fake}\n")
        ev = sha256_hex(open(lp, "rb").read())
        got = denied(lambda: w.result(c, "FX-1", "PASS", log_path=lp))
        kept = os.path.exists(os.path.join(w.r.evidence_store, ev))
        out.append((kind, got, kept))
    st = w.new_referee().state()
    ok = all(g and "refused" in g and not k for _, g, k in out) and not st["results"]
    return ("PASS-SIM", "; ".join(f"{k}: {g}" for k, g, _ in out[:1]) + f" (+{len(out) - 1} more kinds)") if ok else \
        ("FAIL", f"{out} / results={len(st['results'])}")


@extra("SEC-02", "a build file holding a private key is refused and never stored")
def sec02():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    data = ("build " + _fake_secrets()["private key"] + "\nabc\n").encode()
    path = os.path.join(w.builds, "leaky.bin"); open(path, "wb").write(data)
    got = denied(lambda: w.submit("builder", g["grant_id"], path))
    stored = os.path.exists(os.path.join(w.r.store, sha256_hex(data)))
    st = w.new_referee().state()
    ok = bool(got) and "refused" in got and not stored and not st["candidates"]
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got} / stored={stored}")


@extra("SEC-03", "a note or reason holding a password is refused; clean ones still go through")
def sec03():
    w = World()
    a = denied(lambda: w.r.worker_claim("builder", "all pass, " + _fake_secrets()["password"]))
    b = denied(lambda: w.r.mark_down("builder", "down; " + _fake_secrets()["api key"]))
    w.r.worker_claim("builder", "all pass"); w.save_anchor()
    notes = [e for e in w.lines() if e["type"] == "NOTE"]
    ok = bool(a) and bool(b) and "refused" in a and "refused" in b and len(notes) == 1
    return ("PASS-SIM", f"{a}; {b}") if ok else ("FAIL", f"{a} / {b} / notes={len(notes)}")



@extra("R17-01", "marker gone at the last check, put-back fails AND the withdrawal fails: still never counted")
def r1701():
    import builtins
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build"])
    real_open, blocked = builtins.open, []
    def open2(path, *a, **k):
        if blocked and os.fspath(path) == w.ledger() and a and a[0] == "r+":
            raise PermissionError("record book can't be written right now")
        return real_open(path, *a, **k)
    def effect():
        os.remove(w.r._marker_path())
        w.r._set_marker = lambda rec: (_ for _ in ()).throw(OSError("disk full"))
        blocked.append(1)
    undo = _during_final_sync(w, effect)
    w.mod.open = open2
    try:
        got = denied(lambda: _use_direct(w, g))
    finally:
        del w.mod.open; undo(); w.r.__dict__.pop("_set_marker", None)
    st = w.new_referee().state()
    ok = bool(got) and not st["grant_uses"]
    return ("PASS-SIM", f"{got}; a DONE with no marker was withdrawn on the next read") if ok else \
        ("FAIL", f"{got} / uses={len(st['grant_uses'])}")


@extra("R17-02", "a readable marker naming a record that is not waiting: recovery withdraws, never stops")
def r1702():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    _cut_after_done(w, c)
    g0 = w.lines()[0]
    open(w.r._marker_path(), "w").write(json.dumps({"seq": g0["seq"], "hash": g0["hash"]}))
    try:
        st = w.new_referee().state(); why = None
    except Exception as e:
        st, why = None, str(e)
    ok = why is None and "FIXTURE-A" not in st["authorized"] and not w.r._marker_open()
    return ("PASS-SIM", "invalid marker target handled as damaged: the unfinished yes was withdrawn") if ok else ("FAIL", f"{why}")


@extra("R17-03", "an approval lost during the last marker read: the yes is withdrawn")
def r1703():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    ap = [e["body"] for e in w.lines() if e["type"] == "APPROVAL"][0]
    path = w.r._receipt_path("APPROVAL", dict(ap))
    undo = _nth_call(w.r, "_marker_names", 1, lambda: os.rename(path, path + ".gone"))
    try:
        got = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    finally:
        undo()
    os.rename(path + ".gone", path)
    st = w.new_referee().state()
    ok = bool(got) and "FIXTURE-A" not in st["authorized"]
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got} / authorized={list(st['authorized'])}")


@extra("R17-04", "a raw log or build left by a failed sync is forced to disk again on the retry")
def r1704():
    w = World()
    c, _ = w.build("FIXTURE-A", "y")
    lp = w.write_log(c, "FX-1", "PASS")
    data = open(lp, "rb").read(); ev = sha256_hex(data)
    os.makedirs(w.r.evidence_store, exist_ok=True)
    open(os.path.join(w.r.evidence_store, ev), "wb").write(data)          # left behind, never synced
    seen, names = [], {}
    real_open, real_sync = w.mod.__dict__.get("open", open), w.mod.os.fsync
    def open2(path, *a, **k):
        f = real_open(path, *a, **k)
        try:
            names[f.fileno()] = os.path.abspath(os.fspath(path))
        except Exception:
            pass
        return f
    def sync2(fd):
        seen.append(names.get(fd, "?")); return real_sync(fd)
    w.mod.open = open2; w.mod.os.fsync = sync2
    try:
        w.result(c, "FX-1", "PASS", log_path=lp)
    finally:
        del w.mod.open; w.mod.os.fsync = real_sync
    ep = os.path.abspath(os.path.join(w.r.evidence_store, ev))
    led = os.path.abspath(w.ledger())
    ok = ep in seen and led in seen[seen.index(ep) + 1:]
    return ("PASS-SIM", "the left-behind raw log was synced before its record") if ok else ("FAIL", f"log synced={ep in seen}")


@extra("R17-05", "a new signed receipt missing before the first fingerprint: NO, never a missing=missing match")
def r1705():
    w = World(); c, _ = w.build("FIXTURE-A", "k")
    real_keep = w.r._keep_record
    def keep_then_lose(typ, body):
        real_keep(typ, body)
        p = w.r._receipt_path(typ, body)
        os.rename(p, p + ".gone")
    w.r._keep_record = keep_then_lose
    try:
        got = denied(lambda: w.result(c, "FX-1", "PASS"))
    finally:
        del w.r._keep_record
    results_now = sum(1 for e in w.lines() if e["type"] == "RESULT")
    ok = bool(got) and "kept copy" in got and results_now == 0
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got} / results={results_now}")


@extra("R17-06", "a policy file or outside copy swapped just before the first fingerprint is never a starting point")
def r1706():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build"])
    good_pol = open(w.policy_path, "rb").read()
    undo = _nth_call(w.r, "_inputs", 1, lambda: open(w.policy_path, "ab").write(b" "))
    try:
        a = denied(lambda: _use_direct(w, g))
    finally:
        undo()
    open(w.policy_path, "wb").write(good_pol)
    uses_a = len(w.new_referee().state()["grant_uses"])
    good_anchor = open(w.anchor_path, "rb").read()
    def swap_anchor():
        x = json.loads(good_anchor); x["hash"] = "0" * 64          # same watched-file map, wrong book hash
        open(w.anchor_path, "w").write(json.dumps(x))
    undo = _nth_call(w.r, "_inputs", 1, swap_anchor)
    try:
        b = denied(lambda: _use_direct(w, g))
    finally:
        undo()
    open(w.anchor_path, "wb").write(good_anchor)
    uses_b = len(w.new_referee().state()["grant_uses"])
    ok = bool(a) and "policy" in a and uses_a == 0 and bool(b) and "outside copy" in b and uses_b == 0
    return ("PASS-SIM", f"{a}; {b}") if ok else ("FAIL", f"{a} / {b} / uses={uses_a},{uses_b}")



def _track_syncs(w):
    """Record which files get forced to disk, in order. Returns (seen, undo)."""
    seen, names = [], {}
    real_open, real_sync = w.mod.__dict__.get("open", open), w.mod.os.fsync
    def open2(path, *a, **k):
        f = real_open(path, *a, **k)
        try:
            names[f.fileno()] = os.path.abspath(os.fspath(path))
        except Exception:
            pass
        return f
    def sync2(fd):
        seen.append(names.get(fd, "?")); return real_sync(fd)
    w.mod.open = open2; w.mod.os.fsync = sync2
    def undo():
        w.mod.__dict__.pop("open", None); w.mod.os.fsync = real_sync
    return seen, undo


@extra("R18-01", "the OPEN marker lost during the last book read, or a FINISHED marker without the stamp: never counted")
def r1801():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    undo = _nth_call(w.r, "_marker_names", 1, lambda: os.remove(w.r._marker_path()))   # right before it is moved aside
    try:
        a = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    finally:
        undo()
    st = w.new_referee().state()
    ok_a = bool(a) and "FIXTURE-A" not in st["authorized"]
    w2 = World(); c2, _ = w2.ready_a(); w2.save_anchor()
    _cut_after_done(w2, c2)
    yes = [e for e in w2.lines() if e["type"] == "AUTHORIZED"][-1]
    open(w2.r._marker_path(), "w").write(json.dumps({"seq": yes["seq"], "hash": yes["hash"], "finished": True}))
    st2 = w2.new_referee().state()
    ok_b = "FIXTURE-A" not in st2["authorized"]
    ok = ok_a and ok_b
    return ("PASS-SIM", f"{a}; an unstamped FINISHED was treated as damaged and the yes withdrawn") if ok else \
        ("FAIL", f"{a} / authorized={list(st['authorized'])} / forged={list(st2['authorized'])}")


@extra("R18-02", "a marker with a negative record number: recovery withdraws, never stops")
def r1802():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    _cut_after_done(w, c)
    open(w.r._marker_path(), "w").write(json.dumps({"seq": -9999, "hash": "a" * 64}))
    try:
        st = w.new_referee().state(); why = None
    except Exception as e:
        st, why = None, f"{type(e).__name__}: {e}"
    ok = why is None and "FIXTURE-A" not in st["authorized"]
    return ("PASS-SIM", "negative marker handled as damaged: the unfinished yes was withdrawn") if ok else ("FAIL", f"{why}")


@extra("R18-03", "a finding recovered after a crash: its kept copy is forced to disk before it goes in the book")
def r1803():
    w = World(); c, _ = w.build("FIXTURE-A", fails=("FX-1",))
    w.r._test_hook_before_commit = lambda: (_ for _ in ()).throw(KeyboardInterrupt("power cut"))
    try:
        w.result(c, "FX-1", "FAIL")
    except KeyboardInterrupt:
        pass
    kp = os.path.abspath(os.path.join(w.r.record_store, [n for n in os.listdir(w.r.record_store) if n.startswith("RESULT-")][0]))
    seen, undo = _track_syncs(w)
    try:
        st = w.new_referee().state()
    finally:
        undo()
    led = os.path.abspath(w.ledger())
    ok = st["candidates"][c].get("failed") == "FX-1 FAIL" and kp in seen and led in seen[seen.index(kp) + 1:]
    return ("PASS-SIM", "kept copy synced, then the FAIL recorded") if ok else ("FAIL", f"synced={kp in seen}")


@extra("R18-04", "an older valid outside copy swapped in between the decision and the yes: NO")
def r1804():
    w = World(); c, _ = w.build("FIXTURE-A", "o")
    older = open(w.anchor_path, "rb").read()                     # valid, but from earlier in the book
    w.result(c, "FX-1"); w.result(c, "FX-2"); w.review(c); w.approve("signoff", "FIXTURE-A", c); w.save_anchor()
    current = open(w.anchor_path, "rb").read()
    undo = _nth_call(w.r, "_inputs", 3, lambda: open(w.anchor_path, "wb").write(older))   # right before the yes write's baseline
    try:
        got = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    finally:
        undo()
    open(w.anchor_path, "wb").write(current)
    yes = w.promoted()
    ok = bool(got) and yes == 0
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got} / yes={yes}")


@extra("R18-05", "an invalidation whose line could not be synced is never reported as done")
def r1805():
    w = World(); w.full_gate_a()
    w.r._test_hook_fsync = lambda: (_ for _ in ()).throw(OSError("disk reported an error"))
    got = denied(lambda: w.r.invalidate("FIXTURE-A", "art changed"))
    w.r._test_hook_fsync = None
    ok = bool(got) and "not reported as done" in got
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got}")


@extra("R18-06", "secrets in quoted settings, UTF-16 logs, zipped builds and art files are all refused")
def r1806():
    import zipfile as _zf, io as _io
    fake = _fake_secrets()
    w = World(); c, _ = w.build("FIXTURE-A", "u")
    lp = w.write_log(c, "FX-1", "PASS")
    text = open(lp, encoding="utf-8").read() + '{"pass' + 'word": "NotRealNotReal"}\n'
    open(lp, "wb").write(text.encode("utf-16"))
    a = denied(lambda: w.result(c, "FX-1", "PASS", log_path=lp))
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    buf = _io.BytesIO(); z = _zf.ZipFile(buf, "w", _zf.ZIP_DEFLATED)
    z.writestr("Config/Default.ini", fake["password"]); z.writestr("Game.pak", os.urandom(2048)); z.close()
    zp = os.path.join(w.builds, "packed.zip"); open(zp, "wb").write(buf.getvalue())
    b = denied(lambda: w.submit("builder", g["grant_id"], zp))
    artp = os.path.join(w.d, "art", "leaky.png"); os.makedirs(os.path.dirname(artp), exist_ok=True)
    open(artp, "wb").write(b"PNG..." + fake["api key"].encode())
    art_ref = sha256_hex(open(artp, "rb").read())
    bp = os.path.join(w.builds, "clean.bin"); open(bp, "wb").write(b"clean build " + os.urandom(8).hex().encode())
    n = nonce(); sha = sha256_hex(open(bp, "rb").read())
    p = {"grant_id": g["grant_id"], "artifact_sha256": sha, "art_ref": art_ref, "deps": [], "nonce": n}
    cc = denied(lambda: w.r.submit_candidate("builder", g["grant_id"], bp, art_ref=art_ref, deps=[], nonce=n,
                                             sig=w.sig("builder", p), art_path=artp))
    kept_art = os.path.exists(os.path.join(w.r.art_store, art_ref))
    ok = all(x and "refused" in x for x in (a, b, cc)) and not kept_art
    return ("PASS-SIM", f"{a} | {b} | {cc}") if ok else ("FAIL", f"{a} / {b} / {cc} / art kept={kept_art}")


@extra("R18-07", "no caller value (who wrote it, a dependency name) can put a secret in the book")
def r1807():
    fake = _fake_secrets()
    w = World()
    a = denied(lambda: w.r.worker_claim(fake["api key"], "all pass"))
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    bp = os.path.join(w.builds, "d.bin"); open(bp, "wb").write(b"build " + os.urandom(8).hex().encode())
    b = denied(lambda: w.submit("builder", g["grant_id"], bp, deps=[fake["api key"]]))
    book = open(w.ledger(), "rb").read()
    leaked = w.mod.secret_found(book)
    ok = bool(a) and "refused" in a and bool(b) and not leaked
    return ("PASS-SIM", f"{a} | {b} | nothing secret in the book") if ok else ("FAIL", f"{a} / {b} / leaked={leaked}")



@extra("R19-01", "a grant that runs out while FINISHED is prepared, or the marker lost during the evidence read: NO")
def r1901():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build"], ttl_s=60)
    real = w.r._prepare_marker
    def prep(rec, finished, key=None, closing=None):
        if finished:
            w.clock.t = g["expires"] + 1
        return real(rec, finished, key, closing)
    w.r._prepare_marker = prep
    try:
        a = denied(lambda: _use_direct(w, g))
    finally:
        del w.r._prepare_marker
    uses_a = len(w.new_referee().state()["grant_uses"])
    w2 = World(); g2 = w2.grant("builder", "FIXTURE-A", ["build"])
    undo2 = _nth_call(w2.r, "_marker_names", 1, lambda: os.remove(w2.r._marker_path()))   # lost before the move
    try:
        b = denied(lambda: _use_direct(w2, g2))
    finally:
        undo2()
    uses_b = len(w2.new_referee().state()["grant_uses"])
    ok = bool(a) and "expired" in a and uses_a == 0 and bool(b) and "confirmation marker" in b and uses_b == 0
    return ("PASS-SIM", f"{a}; {b}") if ok else ("FAIL", f"{a} / {b} / uses={uses_a},{uses_b}")


@extra("R19-02", "a decision that fingerprints an older outside copy than its head check read: NO")
def r1902():
    w = World(); c, _ = w.build("FIXTURE-A", "h")
    older = open(w.anchor_path, "rb").read()
    w.result(c, "FX-1"); w.result(c, "FX-2"); w.review(c); w.approve("signoff", "FIXTURE-A", c); w.save_anchor()
    current = open(w.anchor_path, "rb").read()
    real_head = w.r._anchor_at_head
    def head_sees_current(lines):
        open(w.anchor_path, "wb").write(current)
        try:
            return real_head(lines)
        finally:
            open(w.anchor_path, "wb").write(older)
    w.r._anchor_at_head = head_sees_current
    undo = _nth_call(w.r, "_inputs", 1, lambda: open(w.anchor_path, "wb").write(older))
    try:
        got = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    finally:
        undo(); del w.r._anchor_at_head
    open(w.anchor_path, "wb").write(current)
    ok = bool(got) and w.promoted() == 0
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got} / yes={w.promoted()}")


@extra("R19-03", "a crash-cut finding whose raw log is missing at recovery waits; it is never recorded unsynced")
def r1903():
    w = World(); c, _ = w.build("FIXTURE-A", fails=("FX-1",))
    w.r._test_hook_before_commit = lambda: (_ for _ in ()).throw(KeyboardInterrupt("power cut"))
    try:
        w.result(c, "FX-1", "FAIL")
    except KeyboardInterrupt:
        pass
    ev = [n for n in os.listdir(w.r.evidence_store)][0]
    ep = os.path.join(w.r.evidence_store, ev)
    os.rename(ep, ep + ".away")
    waiting = denied(lambda: w.new_referee().state())
    none_yet = not any(e["type"] == "RESULT" for e in w.lines())
    os.rename(ep + ".away", ep)
    st = w.new_referee().state()
    ok = bool(waiting) and none_yet and st["candidates"][c].get("failed") == "FX-1 FAIL"
    return ("PASS-SIM", f"{waiting}; recorded once the raw log was back") if ok else ("FAIL", f"{waiting} / none_yet={none_yet}")


@extra("R19-04", "a build lost while its test result is being recorded: NO, and an alarm")
def r1904():
    w = World(); c, _ = w.build("FIXTURE-A", "b")
    sp = w.store_copy(c)
    w.r._test_hook_after_write = lambda: os.rename(sp, sp + ".gone")
    try:
        got = denied(lambda: w.result(c, "FX-1", "PASS"))
    finally:
        w.r._test_hook_after_write = None
    os.rename(sp + ".gone", sp)
    ok = bool(got) and "stored build" in got and len(w.incidents("stored build")) >= 1
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got}")


@extra("R19-05", "archives nested too deep, or that can't be opened, are refused (never waved through)")
def r1905():
    import zipfile as _zf, io as _io
    def z(name, data):
        b = _io.BytesIO(); f = _zf.ZipFile(b, "w", _zf.ZIP_DEFLATED); f.writestr(name, data); f.close(); return b.getvalue()
    deep = _fake_secrets()["password"].encode()
    for i in range(5):
        deep = z(f"layer{i}.zip" if i else "cfg.ini", deep)
    broken = b"PK\x03\x04" + os.urandom(200)
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    out = []
    for nm, data in (("deep.zip", deep), ("broken.zip", broken)):
        p = os.path.join(w.builds, nm); open(p, "wb").write(data)
        out.append(denied(lambda: w.submit("builder", g["grant_id"], p)))
    ok = all(x and "refused" in x for x in out)
    return ("PASS-SIM", " | ".join(out)) if ok else ("FAIL", f"{out}")


@extra("R19-06", "a secret in any signed value is refused BEFORE its kept copy is written; JSON quoting can't hide one")
def r1906():
    w = World(); c, _ = w.build("FIXTURE-A", "n")
    fake = _fake_secrets()["api key"]
    a = denied(lambda: w.result(c, "FX-1", "PASS", n=fake))
    kept = [open(os.path.join(w.r.record_store, f), "rb").read() for f in os.listdir(w.r.record_store)]
    leaked = any(w.mod.secret_found(k) for k in kept)
    b = denied(lambda: w.r.worker_claim('{"pass' + 'word": "NotRealNotReal"}', "all pass"))
    ok = bool(a) and "refused" in a and not leaked and bool(b) and "refused" in b
    return ("PASS-SIM", f"{a} | {b}") if ok else ("FAIL", f"{a} / leaked={leaked} / {b}")


@extra("R19-07", "setup and a repeated export force their files to disk before reporting success")
def r1907():
    w = World()
    root2 = os.path.join(w.d, "ref2")
    r2 = w.mod.Referee(root2, w.policy_path, now=w.clock)
    actors = {"signoff": attest_actor(dict(BASE_ACTORS["signoff"], pub_hex=public_hex(secrets.token_bytes(32))))}
    seen, undo = _track_syncs(w)
    try:
        r2.setup(actors)
    finally:
        undo()
    setup_ok = os.path.abspath(r2.ledger_path) in seen and os.path.abspath(r2.key_path) in seen
    w.save_anchor()
    seen2, undo = _track_syncs(w)
    try:
        w.r.anchor()                                            # same head: the receipt already exists
    finally:
        undo()
    a = json.load(open(w.anchor_path))
    rp = os.path.abspath(os.path.join(w.r.anchor_store, f"{a['seq']}-{a['hash']}.json"))
    ok = setup_ok and rp in seen2
    return ("PASS-SIM", "book, key and export receipt synced") if ok else ("FAIL", f"setup={setup_ok} / receipt={rp in seen2}")


@extra("R19-08", "an extra field slipped into a line of the record book is caught as tampering")
def r1908():
    w = World(); w.r.worker_claim("builder", "x"); w.save_anchor()
    lines = open(w.ledger(), encoding="utf-8").read().splitlines()
    e = json.loads(lines[-1]); e["note"] = "added later"
    lines[-1] = json.dumps(e, sort_keys=True, separators=(",", ":"))
    open(w.ledger(), "w", encoding="utf-8", newline="\n").write("\n".join(lines) + "\n")
    got = denied(lambda: w.new_referee().state())
    ok = bool(got) and "altered" in got
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got}")



@extra("R20-01", "a crash-kept FAIL whose raw log is briefly the wrong file WAITS, and is recorded once it is right")
def r2001():
    w = World(); c, _ = w.build("FIXTURE-A", fails=("FX-1",))
    w.r._test_hook_before_commit = lambda: (_ for _ in ()).throw(KeyboardInterrupt("power cut"))
    try:
        w.result(c, "FX-1", "FAIL")
    except KeyboardInterrupt:
        pass
    ev = os.listdir(w.r.evidence_store)[0]
    ep = os.path.join(w.r.evidence_store, ev)
    good = open(ep, "rb").read()
    open(ep, "wb").write(good + b"\nbriefly wrong\n")
    waiting = denied(lambda: w.new_referee().state())
    set_aside = any(e["type"] == "INCIDENT" and "never written" in str(e["body"].get("what")) for e in w.lines())
    open(ep, "wb").write(good)
    st = w.new_referee().state()
    ok = bool(waiting) and "waiting" in waiting and not set_aside and st["candidates"][c].get("failed") == "FX-1 FAIL"
    return ("PASS-SIM", f"{waiting}; the FAIL was recorded once the log was right") if ok else \
        ("FAIL", f"{waiting} / set_aside={set_aside} / failed={st['candidates'][c].get('failed')}")


@extra("R20-02", "a prepared FINISHED never outlives a failed check or a crash")
def r2002():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build"], ttl_s=60)
    undo = _during_final_sync(w, lambda: setattr(w.clock, "t", g["expires"] + 1))
    try:
        a = denied(lambda: _use_direct(w, g))
    finally:
        undo()
    left_a = os.path.exists(w.r._marker_path() + ".fin.tmp")
    w2 = World(); g2 = w2.grant("builder", "FIXTURE-A", ["build"])
    real = w2.r._prepare_marker
    def prep_then_cut(rec, finished, key=None, closing=None):
        out = real(rec, finished, key, closing)
        if finished:
            raise KeyboardInterrupt("power cut")
        return out
    w2.r._prepare_marker = prep_then_cut
    try:
        _use_direct(w2, g2)
    except KeyboardInterrupt:
        pass
    finally:
        del w2.r._prepare_marker
    st = w2.new_referee().state()
    left_b = os.path.exists(w2.r._marker_path() + ".fin.tmp")
    ok = bool(a) and not left_a and not left_b and not st["grant_uses"]
    return ("PASS-SIM", "no prepared FINISHED left after a failed check or a crash") if ok else \
        ("FAIL", f"{a} / left={left_a},{left_b} / uses={len(st['grant_uses'])}")


@extra("R20-03", "a public key with a hidden low-order part is refused (two keys, one signer)")
def r2003():
    w = World()
    E = w.mod.ed25519
    pk = bytes.fromhex(public_hex(secrets.token_bytes(32)))
    A = E._decompress(pk); T = None
    for y in range(2, 5000):
        P = E._decompress(y.to_bytes(32, "little"))
        if P is not None:
            S = E._mul(E.q, P)
            if not E._equal(S, E._IDENT):
                T = S; break
    mixed = E._compress(E._add(A, T)).hex()
    r2 = w.mod.Referee(os.path.join(w.d, "ref3"), w.policy_path, now=w.clock)
    got = denied(lambda: r2.setup({"signoff": attest_actor(dict(BASE_ACTORS["signoff"], pub_hex=pk.hex())),
                                   "helper": dict(BASE_ACTORS["helper"], pub_hex=mixed)}))
    ok = bool(got) and "unsafe" in got
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got}")


@extra("R20-04", "a duplicated field in a record-book line is caught as tampering")
def r2004():
    w = World(); w.r.worker_claim("builder", "x"); w.save_anchor()
    lines = open(w.ledger(), encoding="utf-8").read().splitlines()
    last = lines[-1]
    lines[-1] = last[:-1] + ',"type":' + json.dumps(json.loads(last)["type"]) + "}"
    open(w.ledger(), "w", encoding="utf-8", newline="\n").write("\n".join(lines) + "\n")
    got = denied(lambda: w.new_referee().state())
    ok = bool(got) and ("altered" in got or "unreadable" in got)
    return ("PASS-SIM", got) if ok else ("FAIL", f"{got}")


@extra("R20-05", "secret check: quoted passphrases with spaces, packed formats it can't open, whole-value scrubbing")
def r2005():
    w = World()
    phrase = 'pass' + 'word = "not a real pass phrase"'
    a = denied(lambda: w.r.worker_claim("builder", phrase))
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    gz = os.path.join(w.builds, "b.bin.gz"); open(gz, "wb").write(b"\x1f\x8b\x08\x00" + os.urandom(64))
    b = denied(lambda: w.submit("builder", g["grant_id"], gz))
    key_block = "-----BEGIN " + "PRIVATE KEY-----\nMIIBshouldvanish\n-----END " + "PRIVATE KEY-----"
    scrubbed = w.r._secret_safe("INCIDENT", {"what": "diag: " + key_block})
    ok = bool(a) and "refused" in a and bool(b) and "refused" in b and "MIIB" not in json.dumps(scrubbed)
    return ("PASS-SIM", f"{a} | {b} | diagnostic blanked whole") if ok else ("FAIL", f"{a} / {b} / {scrubbed}")


@extra("R20-06", "a refused caller value leaves nothing kept: no raw log, no build, no art")
def r2006():
    fake = _fake_secrets()["api key"]
    w = World(); c, _ = w.build("FIXTURE-A", "q")
    before = set(os.listdir(w.r.evidence_store))
    a = denied(lambda: w.result(c, "FX-1", "PASS", n=fake))
    kept_log = set(os.listdir(w.r.evidence_store)) != before
    g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    bp = os.path.join(w.builds, "e.bin"); data = b"build " + os.urandom(8).hex().encode(); open(bp, "wb").write(data)
    b = denied(lambda: w.submit("builder", g["grant_id"], bp, deps=[fake]))
    kept_build = os.path.exists(os.path.join(w.r.store, sha256_hex(data)))
    ok = bool(a) and bool(b) and not kept_log and not kept_build
    return ("PASS-SIM", f"{a} | {b}") if ok else ("FAIL", f"log kept={kept_log} / build kept={kept_build}")


@extra("R20-07", "a signed finding whose book line is lost before its last comparison is never reported as recorded")
def r2007():
    w = World(); c, _ = w.build("FIXTURE-A", "m")
    led = w.ledger()
    w.r._test_hook_after_write = lambda: os.rename(led, led + ".away")
    try:
        got = denied(lambda: w.result(c, "FX-1", "PASS"))
    finally:
        w.r._test_hook_after_write = None
        if os.path.exists(led + ".away"):
            os.replace(led + ".away", led)
    ok = bool(got)
    return ("PASS-SIM", got) if ok else ("FAIL", "reported as recorded")


@extra("R20-08", "export forces the record book to disk before certifying its end")
def r2008():
    w = World(); w.r.worker_claim("builder", "x")
    seen, undo = _track_syncs(w)
    try:
        w.r.anchor()
    finally:
        undo()
    ok = os.path.abspath(w.ledger()) in seen
    return ("PASS-SIM", "book synced before export") if ok else ("FAIL", "book not synced")



@extra("R21-01", "a review or approval holding a secret is refused BEFORE its receipt is kept")
def r2101():
    fake = _fake_secrets()["api key"]
    w = World(); c, _ = w.build("FIXTURE-A", "v"); w.result(c, "FX-1"); w.result(c, "FX-2")
    before = set(os.listdir(w.r.record_store))
    a = denied(lambda: w.review(c, n=fake))
    b = denied(lambda: w.approve("signoff", "FIXTURE-A", c, n=fake))
    new = set(os.listdir(w.r.record_store)) - before
    leaked = any(w.mod.secret_found(open(os.path.join(w.r.record_store, f), "rb").read()) for f in new)
    ok = bool(a) and bool(b) and "refused" in a and "refused" in b and not new and not leaked
    return ("PASS-SIM", f"{a} | {b}") if ok else ("FAIL", f"new receipts={sorted(new)} / leaked={leaked}")


@extra("R21-02", "zip tricks: data in a folder entry, a packed file inside, a nested zip behind a preamble")
def r2102():
    import zipfile as _zf, io as _io, gzip as _gz
    pw = _fake_secrets()["password"].encode()
    def z(entries):
        b = _io.BytesIO(); f = _zf.ZipFile(b, "w", _zf.ZIP_DEFLATED)
        for n, d in entries:
            f.writestr(n, d)
        f.close(); return b.getvalue()
    cases = {"folder entry": z([("folder/", pw)]),
             "gzip inside": z([("a.gz", _gz.compress(b"hello"))]),
             "nested zip with preamble": z([("setup.exe", b"MZ" + b"\0" * 500 + z([("cfg.ini", pw)]))])}
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    out = {}
    for name, data in cases.items():
        p = os.path.join(w.builds, name.replace(" ", "_") + ".zip"); open(p, "wb").write(data)
        out[name] = denied(lambda: w.submit("builder", g["grant_id"], p))
    clean = w.mod.secret_found(z([("a.txt", b"hello world"), ("b/c.txt", b"fine")]))
    ok = all(v and "refused" in v for v in out.values()) and clean is None
    return ("PASS-SIM", " | ".join(f"{k}: refused" for k in out)) if ok else ("FAIL", f"{out} / clean={clean}")


@extra("R21-03", "a duplicated field in the confirmation marker or an export receipt is caught")
def r2103():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    _cut_after_done(w, c)
    yes = [e for e in w.lines() if e["type"] == "AUTHORIZED"][-1]
    open(w.r._marker_path(), "w").write('{"seq":%d,"hash":"%s","seq":%d}' % (yes["seq"] + 1, yes["hash"], yes["seq"]))
    st = w.new_referee().state()
    ok_marker = "FIXTURE-A" not in st["authorized"]
    w2 = World(); w2.r.worker_claim("builder", "x"); w2.save_anchor()
    a = json.load(open(w2.anchor_path))
    rp = os.path.join(w2.r.anchor_store, f"{a['seq']}-{a['hash']}.json")
    raw = open(rp, encoding="utf-8").read()
    open(rp, "w", encoding="utf-8").write(raw[:-1] + ',"issued_at":' + json.dumps(json.loads(raw)["issued_at"]) + "}")
    ok_receipt = w2.r._anchor_issued_at(a["seq"], a["hash"]) is None
    ok = ok_marker and ok_receipt
    return ("PASS-SIM", "duplicated marker field = damaged marker; duplicated receipt field = not a valid receipt") if ok \
        else ("FAIL", f"marker={ok_marker} / receipt={ok_receipt}")


@extra("R22-01", "a TAR (packed folder) is refused, on its own or inside a zip, new or old style")
def r2201():
    import zipfile as _zf, io as _io, gzip as _gz, tarfile as _tf
    pw = _fake_secrets()["password"].encode()
    def tar(entries, fmt=_tf.PAX_FORMAT):
        b = _io.BytesIO(); t = _tf.open(fileobj=b, mode="w", format=fmt)
        for n, d in entries:
            ti = _tf.TarInfo(n); ti.size = len(d); t.addfile(ti, _io.BytesIO(d))
        t.close(); return b.getvalue()
    def oldtar(entries):                       # pre-POSIX header: no "ustar" mark at all
        raw = bytearray(tar(entries, _tf.GNU_FORMAT)); raw[257:265] = b"\0" * 8
        chk = sum(raw[:148]) + 8 * 32 + sum(raw[156:512])
        raw[148:156] = b"%06o\0 " % chk
        return bytes(raw)
    def z(entries):
        b = _io.BytesIO(); f = _zf.ZipFile(b, "w", _zf.ZIP_DEFLATED)
        for n, d in entries:
            f.writestr(n, d)
        f.close(); return b.getvalue()
    hidden = [("cfg.ini.gz", _gz.compress(pw))]
    cases = {"tar alone": tar(hidden), "tar inside zip": z([("art.tar", tar(hidden))]),
             "old-style tar inside zip": z([("art.tar", oldtar(hidden))]),
             "plain tar inside zip": z([("art.tar", tar([("readme.txt", b"hello")]))])}
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build", "submit"])
    out = {}
    for name, data in cases.items():
        p = os.path.join(w.builds, name.replace(" ", "_") + ".zip"); open(p, "wb").write(data)
        out[name] = denied(lambda: w.submit("builder", g["grant_id"], p))
    clean = w.mod.secret_found(z([("a.txt", b"hello world" * 100), ("b/c.bin", bytes(range(256)) * 4)]))
    ok = all(v and "refused" in v for v in out.values()) and clean is None
    return ("PASS-SIM", " | ".join(f"{k}: refused" for k in out)) if ok else ("FAIL", f"{out} / clean={clean}")


@extra("R22-02", "an export receipt with an extra field, a changed layout, or damage is never trusted or overwritten")
def r2202():
    w = World(); w.r.worker_claim("builder", "x"); w.save_anchor()
    a = json.load(open(w.anchor_path))
    rp = os.path.join(w.r.anchor_store, f"{a['seq']}-{a['hash']}.json")
    good = open(rp, "rb").read()
    def bad(raw):
        open(rp, "wb").write(raw)
        return w.r._anchor_issued_at(a["seq"], a["hash"]) is None
    rec = json.loads(good)
    extra_field = bad(good[:-1] + b',"note":"hi"}')
    relaid = bad(json.dumps(rec, indent=1).encode())
    damaged = bad(good[:len(good) // 2])
    why = denied(lambda: w.r.anchor())          # export again over the damaged receipt
    kept = open(rp, "rb").read() == good[:len(good) // 2]
    open(rp, "wb").write(good)
    restored = w.r._anchor_issued_at(a["seq"], a["hash"]) is not None
    ok = extra_field and relaid and damaged and why and "ALARM" in why and kept and restored
    return ("PASS-SIM", "extra field / new layout / damage = not a valid receipt; export over a damaged one "
                        "raises an ALARM and leaves it as found") if ok \
        else ("FAIL", f"extra={extra_field} relaid={relaid} damaged={damaged} why={why} kept={kept} restored={restored}")


@extra("R22-03", "head() settles half-finished work first (the same recovering read as state())")
def r2203():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    _cut_after_done(w, c)
    r2 = w.new_referee()
    h = r2.head()
    n_after_head = len(w.lines())
    unfinished = r2._marker_unfinished(r2._read(skip_anchor=True))
    r2.state()
    n_after_state = len(w.lines())
    ok = h == w.lines()[-1]["hash"] and not unfinished and n_after_state == n_after_head
    return ("PASS-SIM", "head() finished the cut-off confirmation itself; state() afterwards had nothing left to do") if ok \
        else ("FAIL", f"head_ok={h == w.lines()[-1]['hash']} unfinished={unfinished} lines {n_after_head}->{n_after_state}")


@extra("R23-01", "a crash-kept signed FAIL whose raw log changes for a moment during recovery is never closed out")
def r2301():
    w = World(); c, _ = w.build("FIXTURE-A", fails=("FX-1",))
    def crash():
        raise KeyboardInterrupt("power cut")
    w.r._test_hook_before_commit = crash
    try:
        w.result(c, "FX-1", "FAIL")
    except KeyboardInterrupt:
        pass
    evp = os.path.join(w.r.evidence_store, os.listdir(w.r.evidence_store)[0])
    good = open(evp, "rb").read()
    r2 = w.new_referee()
    real = r2._validate; n = []
    def flicker(*a, **k):                      # the log matches the first check, then changes for a moment
        if not n:
            n.append(1)
            open(evp, "wb").write(good + b"x")
            try:
                return real(*a, **k)
            finally:
                open(evp, "wb").write(good)    # ... and comes back
        return real(*a, **k)
    r2._validate = flicker
    first = denied(lambda: r2.state())
    del r2._validate
    closed = any(e["type"] == "INCIDENT" and "can't be now" in e["body"].get("what", "") for e in w.lines())
    st = w.new_referee().state()
    ok = bool(n) and bool(first) and "waiting to be recorded" in first and not closed \
        and st["candidates"][c].get("failed") == "FX-1 FAIL"
    return ("PASS-SIM", "the FAIL waited while its log was briefly different, then was recorded on the next read") if ok \
        else ("FAIL", f"flicked={bool(n)} first={first} closed={closed} failed={st['candidates'][c].get('failed')}")


@extra("R23-02", "install_id() and anchor() settle half-finished work first (the every-read guard)")
def r2302():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    _cut_after_done(w, c)
    r2 = w.new_referee()
    r2.install_id()
    settled_by_id = not r2._marker_unfinished(r2._read(skip_anchor=True))
    w2 = World(); c2, _ = w2.ready_a(); w2.save_anchor()
    _cut_after_done(w2, c2)
    r3 = w2.new_referee()
    try:
        a = r3.anchor(); exported = True
    except w2.Denied as d:
        a = str(d); exported = False
    settled_by_anchor = not r3._marker_unfinished(r3._read(skip_anchor=True))
    ok = settled_by_id and settled_by_anchor and (not exported or a["hash"] == w2.lines()[-1]["hash"])
    return ("PASS-SIM", "install_id() and anchor() both finished the cut-off confirmation before answering") if ok \
        else ("FAIL", f"id_settled={settled_by_id} anchor_settled={settled_by_anchor} exported={exported} ({a})")


def _crash_kept(w, c, kind):
    """A signed finding kept on disk, then a power cut before the book append."""
    def crash():
        raise KeyboardInterrupt("power cut")
    w.r._test_hook_before_commit = crash
    try:
        if kind == "FAIL":
            w.result(c, "FX-1", "FAIL")
        else:
            w.approve("signoff", "FIXTURE-A", c, "reject")
    except KeyboardInterrupt:
        pass
    w.r._test_hook_before_commit = None


@extra("R24-01", "a crash-kept signed FAIL whose kept copy is briefly changed is never closed out by recovery")
def r2401():
    w = World(); c, _ = w.build("FIXTURE-A", fails=("FX-1",))
    _crash_kept(w, c, "FAIL")
    kp = os.path.join(w.r.record_store, [n for n in os.listdir(w.r.record_store) if n.startswith("RESULT-")][0])
    good = open(kp, "rb").read()
    open(kp, "ab").write(b" ")                                       # briefly different bytes
    first = denied(lambda: w.new_referee().state())
    open(kp, "wb").write(good)                                       # ... and back
    closed = bool(w.incidents("not a valid kept record")) or bool(w.incidents("can't be now"))
    st = w.new_referee().state()
    ok = bool(first) and "not set aside" in first and not closed and st["candidates"][c].get("failed") == "FX-1 FAIL"
    return ("PASS-SIM", "the FAIL waited while its kept copy was briefly changed, then was recorded") if ok \
        else ("FAIL", f"first={first} closed={closed} failed={st['candidates'][c].get('failed')}")


@extra("R24-02", "a crash-kept signed REJECTION is never closed out while its art copy is briefly unreadable")
def r2402():
    w = World(); c, _ = w.ready_a()
    _crash_kept(w, c, "reject")
    kept = [n for n in os.listdir(w.r.record_store) if n.startswith("APPROVAL-")]
    r2 = w.new_referee()
    real = r2._validate
    def no_art(st, typ, body, *a, **k):        # the art copy is unreadable for a moment during validation
        if typ == "APPROVAL":
            raise w.Denied("the referee has no copy of that art revision")
        return real(st, typ, body, *a, **k)
    r2._validate = no_art
    first = denied(lambda: r2.state())
    del r2._validate
    closed = bool(w.incidents("can't be now"))
    st = w.new_referee().state()
    recorded = any(e["type"] == "APPROVAL" and e["body"].get("decision") == "reject" for e in w.lines())
    ok = bool(kept) and bool(first) and "waiting to be recorded" in first and not closed and recorded \
        and "FIXTURE-A" not in st["authorized"]
    return ("PASS-SIM", "the rejection waited while the art copy was unreadable, then was recorded") if ok \
        else ("FAIL", f"kept={kept} first={first} closed={closed} recorded={recorded}")


@extra("R24-03", "install_id() refuses when an issued outside copy has gone missing (not a first setup)")
def r2403():
    w = World(); w.r.worker_claim("builder", "x"); w.save_anchor()
    w.r.anchor()                                                     # an outside copy was issued
    away = w.r.anchor_path + ".away"; os.rename(w.r.anchor_path, away)
    why = denied(lambda: w.new_referee().install_id())
    os.rename(away, w.r.anchor_path)
    back = w.new_referee().install_id() == w.lines()[0]["hash"]
    ok = bool(why) and "missing now" in why and back
    return ("PASS-SIM", f"{why}; restored: the install ID is given again") if ok else ("FAIL", f"{why} / back={back}")


@extra("R24-04", "export never issues watched-file fingerprints that changed during the book sync")
def r2404():
    w = World(); w.full_gate_a()
    real = w.r._sync_book_read                # v0.26: the export syncs and rereads through ONE open file
    def swap_during_sync():
        out = real()
        open(w.fixture, "ab").write(b" swapped during the book sync")
        return out
    w.r._sync_book_read = swap_during_sync
    why = denied(lambda: w.r.anchor())
    return verdict(why, "during the export")


@extra("R25-01", "UTF-16 secrets are found even when the opening bytes don't look like UTF-16")
def r2501():
    w = World(); pw = _fake_secrets()["password"]
    lead = "\u4e2d\u6587" * 2000                  # a long non-ASCII opening: no zero bytes at all
    cases = {"UTF-16-LE, no mark": (lead + " " + pw).encode("utf-16-le"),
             "UTF-16-BE, no mark": (lead + " " + pw).encode("utf-16-be"),
             "UTF-16-LE at an odd offset": b"\x07" + (lead + " " + pw).encode("utf-16-le")}
    hits = {k: w.mod.secret_found(v) for k, v in cases.items()}
    clean = w.mod.secret_found(lead.encode("utf-16-le"))
    ok = all(hits.values()) and clean is None
    return ("PASS-SIM", " | ".join(f"{k}: found" for k in hits)) if ok else ("FAIL", f"{hits} / clean={clean}")


@extra("R25-02", "no stamped FINISHED exists before the last checks; a changed prepared marker is never published")
def r2502():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    seen = []
    w.r._test_hook_after_marker = lambda: seen.append(os.path.exists(w.r._marker_path() + ".fin.tmp"))
    real = w.r._prepare_marker
    def tampered(rec, finished, key=None, closing=None):
        tmp = real(rec, finished, key, closing)
        if finished:
            open(tmp, "ab").write(b" ")                 # changed between preparation and publication
        return tmp
    w.r._prepare_marker = tampered
    why = denied(lambda: w.authorize("FIXTURE-A", c))
    del w.r._prepare_marker
    st = w.new_referee().state()
    ok = seen == [False] and bool(why) and "withdrawn" in why and "FIXTURE-A" not in st["authorized"] \
        and not os.path.exists(w.r._marker_path() + ".fin.tmp")
    return ("PASS-SIM", "no stamped marker during the last checks; the changed one was never published, the yes was withdrawn") if ok \
        else ("FAIL", f"staged_during_checks={seen} why={why} authorized={st['authorized']}")


@extra("R25-03", "a failed FINISHED preparation never leaves its side file behind")
def r2503():
    w = World()
    rec = {"seq": 1, "hash": "0" * 64}
    real = w.mod.os.fsync
    def bad(fd):
        raise OSError("disk reported an error")
    w.mod.os.fsync = bad
    try:
        why = None
        try:
            w.r._prepare_marker(rec, finished=True)
        except OSError as e:
            why = str(e)
    finally:
        w.mod.os.fsync = real
    left = os.path.exists(w.r._marker_path() + ".fin.tmp")
    ok = why is not None and not left
    return ("PASS-SIM", "the sync failed and the side file was removed") if ok else ("FAIL", f"why={why} left={left}")


@extra("R25-04", "a reused kept copy is read, checked and synced through ONE open file")
def r2504():
    w = World(); c, _ = w.build("FIXTURE-A", fails=("FX-1",))
    calls = []
    real = w.mod._verify_sync
    def counting(path, expect):
        calls.append(os.path.basename(path)); return real(path, expect)
    w.mod._verify_sync = counting
    try:
        w.result(c, "FX-1", "FAIL")
    finally:
        w.mod._verify_sync = real
    ok = any(n.startswith("RESULT-") for n in calls)
    return ("PASS-SIM", "the kept copy went through the one-file read-check-sync") if ok else ("FAIL", f"calls={calls}")


@extra("R25-05", "export never issues fingerprints that changed while its receipt was being saved")
def r2505():
    w = World(); w.full_gate_a()
    real_now = w.r.now
    def swap_then_now():
        open(w.fixture, "ab").write(b" swapped during the receipt save")
        return real_now()
    w.r.now = swap_then_now
    why = denied(lambda: w.r.anchor())
    return verdict(why, "during the export")


@extra("R25-06", "install_id() refuses a book with records but no outside copy and no receipts")
def r2506():
    w = World(); w.r.worker_claim("builder", "x"); w.save_anchor()
    away = w.r.anchor_path + ".away"; os.rename(w.r.anchor_path, away)
    store_away = w.r.anchor_store + ".away"
    if os.path.exists(w.r.anchor_store):
        os.rename(w.r.anchor_store, store_away)
    why = denied(lambda: w.new_referee().install_id())
    os.rename(away, w.r.anchor_path)
    if os.path.exists(store_away):
        os.rename(store_away, w.r.anchor_store)
    ok = bool(why) and ("has records but no outside copy" in why or "missing now" in why)
    return ("PASS-SIM", why) if ok else ("FAIL", f"{why}")


@extra("R25-07", "the final comparison reads the book again AFTER the evidence")
def r2507():
    w = World()
    seq = [True, False]
    w.r._book_matches = lambda entries: seq.pop(0) if seq else True
    moved = w.r._moved(None, {}, lambda st: {}, "RESULT", [])
    ok = "record book" in moved and not seq
    return ("PASS-SIM", "a book change during the evidence reads is seen") if ok else ("FAIL", f"{moved}")


@extra("R26-01", "a password setting padded with blank space is found, even across a big-file cut")
def r2601():
    w = World()
    key = ("pass" + "word").encode(); val = ("NotReal" * 2).encode()
    small = b"a" * 1000 + b"\n" + key + b" " * 5000 + b"= " + val + b"\n"
    chunk = w.mod._SCAN_CHUNK
    cut = chunk - 100                                    # the setting straddles the first cut, and its
    big = b"a" * cut + b"\n" + key + b" " * 6000 + b"= " + val + b"\n"   # gap runs past the old 4 KB overlap
    big += b"a" * (2 * chunk + 4096 - len(big))
    pad = b"a" * (chunk - 10) + b"\n" + key + b" " * (w.mod._SCAN_OVERLAP // 2) + b"= " + val
    pad += b"a" * (2 * chunk + 4096 - len(pad))
    hits = {"5000 spaces, small file": w.mod.secret_found(small),
            "6000 spaces across the cut": w.mod.secret_found(big),
            "half a megabyte of spaces across the cut": w.mod.secret_found(pad)}
    clean = w.mod.secret_found(b"a" * (2 * chunk + 4096))
    ok = all(hits.values()) and clean is None
    return ("PASS-SIM", " | ".join(f"{k}: {v}" for k, v in hits.items())) if ok else ("FAIL", f"{hits} / clean={clean}")


@extra("R26-02", "recovery never stamps FINISHED over a book that went back to before its withdrawal")
def r2602():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    _cut_after_done(w, c)
    before = open(w.r.ledger_path, "rb").read()          # the prefix that ends at the DONE
    r2 = w.new_referee()
    real = r2._sync_book_read
    def revert(key=None):
        open(w.r.ledger_path, "wb").write(before)        # the withdrawal vanishes before the sync
        return real(key)
    r2._sync_book_read = revert
    first = denied(lambda: r2.state())
    del r2._sync_book_read
    m = r2._read_marker()
    stamped = bool(m) and bool(m.get("finished"))
    st = w.new_referee().state()                         # the next read withdraws it again
    ok = bool(first) and not stamped and "FIXTURE-A" not in st["authorized"]
    return ("PASS-SIM", "no FINISHED over the reverted book; the next read withdrew the yes again") if ok \
        else ("FAIL", f"first={first} stamped={stamped} authorized={st['authorized']}")


@extra("R26-03", "a grant that expires while FINISHED is staged never counts, crash or no crash")
def r2603():
    w = World(); g = w.grant("builder", "FIXTURE-A", ["build"], ttl_s=60)
    real = w.r._prepare_marker
    def expire_then_crash(rec, finished, key=None, closing=None):
        tmp = real(rec, finished, key, closing)
        if finished:
            w.clock.t = g["expires"] + 1
            raise KeyboardInterrupt("power cut")
        return tmp
    w.r._prepare_marker = expire_then_crash
    try:
        _use_direct(w, g)
    except KeyboardInterrupt:
        pass
    del w.r._prepare_marker
    uses_crash = len(w.new_referee().state()["grant_uses"])
    w2 = World(); g2 = w2.grant("builder", "FIXTURE-A", ["build"], ttl_s=60)
    real2 = w2.r._prepare_marker
    def expire(rec, finished, key=None, closing=None):
        tmp = real2(rec, finished, key, closing)
        if finished:
            w2.clock.t = g2["expires"] + 1
        return tmp
    w2.r._prepare_marker = expire
    why = denied(lambda: _use_direct(w2, g2))
    del w2.r._prepare_marker
    uses_nocrash = len(w2.new_referee().state()["grant_uses"])
    ok = uses_crash == 0 and bool(why) and "expired" in why and uses_nocrash == 0
    return ("PASS-SIM", f"crash: not counted; no crash: {why}") if ok \
        else ("FAIL", f"uses after crash={uses_crash} / {why} / uses={uses_nocrash}")


@extra("R26-04", "a stamping key swapped after the last book check never yields a yes")
def r2604():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    real_moved = w.r._moved; real_key = w.r._key; swapped = []
    def moved(*a, **k):
        out = real_moved(*a, **k); swapped.append(1); return out
    def key():
        return b"\x07" * 32 if swapped else real_key()
    w.r._moved = moved; w.r._key = key
    why = denied(lambda: w.r.authorize("FIXTURE-A", c, w.r.head()))
    del w.r._moved; del w.r._key
    st = w.new_referee().state()
    ok = bool(swapped) and bool(why) and "FIXTURE-A" not in st["authorized"]
    return ("PASS-SIM", f"{why}; with the real key back: not authorized") if ok \
        else ("FAIL", f"swapped={bool(swapped)} why={why} authorized={st['authorized']}")


@extra("R26-05", "export never hands out a fingerprint when the confirmation state changed at the very end")
def r2605():
    w = World(); w.full_gate_a()
    real_now = w.r.now; away = w.r._marker_path() + ".away"
    def lose_marker():
        if os.path.exists(w.r._marker_path()):
            os.rename(w.r._marker_path(), away)
        return real_now()
    w.r.now = lose_marker
    why = denied(lambda: w.r.anchor())
    w.r.now = real_now
    if os.path.exists(away):
        os.rename(away, w.r._marker_path())
    return verdict(why, "changed during the export")


@extra("R26-06", "a first export refused at its very end can be retried")
def r2606():
    w = World(assign=False)                              # a book that holds only its start
    start = w.lines()[0]
    os.remove(w.r.anchor_path)                           # the outside copy never reached its home...
    keep = f"{start['seq']}-{start['hash']}.json"
    others = [n for n in os.listdir(w.r.anchor_store) if n != keep]
    for n in others:
        os.rename(os.path.join(w.r.anchor_store, n), os.path.join(tempfile.mkdtemp(dir=SCRATCH), n))
    has_receipt = os.path.exists(os.path.join(w.r.anchor_store, keep))   # ...but its receipt was saved
    iid = w.new_referee().install_id()
    try:
        a = w.r.anchor(); ok_retry = a["hash"] == start["hash"]
    except w.Denied as d:
        ok_retry = False; a = str(d)
    ok = has_receipt and not others and iid == start["hash"] and ok_retry
    return ("PASS-SIM", "with only the start's receipt on file, install_id and the export retry both work") if ok \
        else ("FAIL", f"receipt={has_receipt} others={others} iid_ok={iid == start['hash']} retry={a}")


@extra("R27-01", "UTF-16 padding longer than the overlap can't carry a setting past a cut")
def r2701():
    w = World(); chunk = w.mod._SCAN_CHUNK
    key = "pass" + "word"; val = "NotReal" * 2
    run = " " * (256 * 1024 - 1)                          # each run just under the old cutoff; the two
    setting = ("\n" + key + run + "=" + run + val + "\n").encode("utf-16-le")   # together pass 1 MB raw
    lead = ("\u4e2d" * ((chunk - 4) // 2)).encode("utf-16-le")      # the key starts 2 bytes before the cut
    data = lead + setting
    data += ("\u4e2d" * ((2 * chunk + 8192 - len(data)) // 2 + 1)).encode("utf-16-le")
    hit = w.mod.secret_found(data)
    clean = w.mod.secret_found(("\u4e2d" * (chunk + 4096)).encode("utf-16-le"))
    ok = bool(hit) and clean is None
    return ("PASS-SIM", f"padded UTF-16 setting across the cut: {hit}") if ok else ("FAIL", f"hit={hit} clean={clean}")


@extra("R27-02", "a quoted password whose own spaces would be squeezed below 8 characters is still found")
def r2702():
    w = World(); key = ("pass" + "word").encode()
    data = b"x\n" + key + b' = "a   b   c"\n'
    hit = w.mod.secret_found(data)
    return ("PASS-SIM", f"found: {hit}") if hit else ("FAIL", "missed")


@extra("R27-03", "a recovery FINISHED never outlives the withdrawal it closed over")
def r2703():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    _cut_after_done(w, c)
    prefix = open(w.r.ledger_path, "rb").read()          # the book ending at the DONE
    w.new_referee().state()                              # recovery: withdraws, closes the marker
    m = w.r._read_marker()
    named = bool(m) and "closing" in m
    open(w.r.ledger_path, "wb").write(prefix)            # the book goes back: the withdrawal vanishes
    st = w.new_referee().state()                         # the next read must withdraw it again
    ok = named and "FIXTURE-A" not in st["authorized"]
    return ("PASS-SIM", "the recovery marker named its withdrawal; with it gone, the yes was withdrawn again") if ok \
        else ("FAIL", f"closing_named={named} authorized={st['authorized']}")


@extra("R27-04", "a staged FINISHED that reaches the live path before the last clock check never counts")
def r2704():
    w = World(); c, _ = w.ready_a(); w.save_anchor()
    real = w.r._prepare_marker
    def staged_then_cut(rec, finished, key=None, closing=None):
        tmp = real(rec, finished, key, closing)
        if finished:
            os.replace(tmp, w.r._marker_path())          # the staged stamp at the live path...
            raise KeyboardInterrupt("power cut")         # ...and the process stops before the clock check
        return tmp
    w.r._prepare_marker = staged_then_cut
    try:
        w.authorize("FIXTURE-A", c)
    except KeyboardInterrupt:
        pass
    del w.r._prepare_marker
    st = w.new_referee().state()
    ok = "FIXTURE-A" not in st["authorized"]
    return ("PASS-SIM", "the stamp without its clean-up proof was withdrawn on the next read") if ok \
        else ("FAIL", f"authorized={st['authorized']}")


@extra("R27-05", "a first-export retry never certifies watched files that changed since its receipt")
def r2705():
    w = World(assign=False)
    os.remove(w.r.anchor_path)                           # the first export was refused at its very end
    open(w.fixture, "ab").write(b" changed before the retry")
    why = denied(lambda: w.r.anchor())
    return verdict(why, "differ from the ones")


# ---------------- Human Sign-Off: approvals by a security-key tap (v0.29) ----------------

def _tap(w, who, p, **kw):
    """A test tap on who's security key over record payload p (kw: rp_id, counter, flags, challenge, typ, cross)."""
    a = w.actors[who]
    w.wa_count[who] = w.wa_count.get(who, 0) + 1
    rp = kw.pop("rp_id", a.get("rp_id", WA_RP))
    ctr = kw.pop("counter", w.wa_count[who])
    return wa_sign(w.keys[who], rp, _canon(dict(p, install=w.install)).encode(), ctr, **kw)


def _ready_unapproved(w, gate="FIXTURE-A"):
    c, _ = w.build(gate)
    for tid in (("FX-1", "FX-2") if gate == "FIXTURE-A" else ("FX-3",)):
        w.result(c, tid)
    w.review(c)
    return c


def _try_approve(w, who, c, sig=None, gate="FIXTURE-A", decision="approve", art_ref=None, **kw):
    n = nonce()
    p = {"gate": gate, "candidate_id": c, "decision": decision, "nonce": n, "art_ref": art_ref}
    s = sig(p) if callable(sig) else (sig or _tap(w, who, p, **kw))
    why = denied(lambda: w.r.record_approval(who, gate, c, decision, n, s, art_ref=art_ref))
    return why, n


def _nothing_recorded(w, c, gate="FIXTURE-A"):
    return not w.r.state()["approvals"].get((gate, c))


def _pin_world():
    return World(extra_actors={
        "signoff_pin": {"kind": "human", "vendor": "human", "role": "human_sign_off", "signer": "webauthn",
                        "rp_id": WA_RP, "cred_id": "c3" * 32, "require_uv": True}})


@extra("SO-01", "Human Sign-Off: a security-key tap approves; the gate opens once; a fresh re-read of the book agrees")
def so01():
    w = World()
    c, _ = w.ready_a()
    w.authorize("FIXTURE-A", c)
    st = w.new_referee().state()
    apps = st["approvals"].get(("FIXTURE-A", c), [])
    bad = all_ok(("gate opened once", w.promoted() == 1, w.promoted()),
                 ("the approval is a tap", bool(apps) and apps[-1]["sig"].startswith("wa1:"), apps),
                 ("registered as a security key", st["actors"]["signoff"].get("signer") == "webauthn", st["actors"]["signoff"]),
                 ("one approver role", st["policy"]["gates"]["FIXTURE-A"]["required_approvals"] == ["human_sign_off"], ""),
                 ("re-read tracks the key's counter", st["wa_counters"].get("signoff") == w.wa_count["signoff"], st["wa_counters"]))
    return bad or ("PASS-SIM", "tap accepted, gate opened once, a fresh re-read agrees and tracks the counter")


@extra("SO-02", "a tap made for a different record (or a different challenge) can't approve this one")
def so02():
    w = World()
    c = _ready_unapproved(w)
    other, n1 = _try_approve(w, "signoff", c, sig=lambda p: _tap(w, "signoff", dict(p, decision="reject")))
    wrong, n2 = _try_approve(w, "signoff", c, challenge="A" * 43)
    b = w.promoted()
    shut = denied(lambda: w.authorize("FIXTURE-A", c))
    nums = w.r.state()["nonces"]
    bad = all_ok(("tap for another record refused", bool(other) and "signature" in other, other),
                 ("wrong challenge refused", bool(wrong) and "signature" in wrong, wrong),
                 ("nothing recorded, numbers unused", _nothing_recorded(w, c) and n1 not in nums and n2 not in nums, ""),
                 ("gate shut", bool(shut) and "missing approval from human_sign_off" in shut and w.promoted() == b, shut),
                 ("incidents logged", len(w.incidents("signature")) >= 2, w.incidents("signature")))
    return bad or ("PASS-SIM", f"{other}; {wrong}")


@extra("SO-03", "a tap for another site, a registration, or a cross-origin tap is refused")
def so03():
    w = World()
    c = _ready_unapproved(w)
    rp, _ = _try_approve(w, "signoff", c, rp_id="evil.example")
    reg, _ = _try_approve(w, "signoff", c, typ="webauthn.create")
    cross, _ = _try_approve(w, "signoff", c, cross=True)
    attested, _ = _try_approve(w, "signoff", c, flags=0x41)
    bad = all_ok(("other relying party refused", bool(rp) and "signature" in rp, rp),
                 ("registration ceremony refused", bool(reg) and "signature" in reg, reg),
                 ("cross-origin refused", bool(cross) and "signature" in cross, cross),
                 ("registration data in an approval refused", bool(attested) and "signature" in attested, attested),
                 ("nothing recorded", _nothing_recorded(w, c), ""))
    return bad or ("PASS-SIM", "other site, registration, cross-origin and attested-data taps all refused")


@extra("SO-04", "no tap (user not present) is refused; a key registered with a PIN needs the PIN")
def so04():
    w = _pin_world()
    c = _ready_unapproved(w)
    notap, _ = _try_approve(w, "signoff", c, flags=0x00)
    nopin, _ = _try_approve(w, "signoff_pin", c, flags=0x01)
    pin, _ = _try_approve(w, "signoff_pin", c, flags=0x05)
    st = w.r.state()
    bad = all_ok(("no tap refused", bool(notap) and "signature" in notap, notap),
                 ("PIN key without PIN refused", bool(nopin) and "signature" in nopin, nopin),
                 ("PIN key with PIN accepted", pin is None, pin),
                 ("exactly the PIN approval recorded", [a["by"] for a in st["approvals"].get(("FIXTURE-A", c), [])] == ["signoff_pin"], ""))
    return bad or ("PASS-SIM", f"{notap}; {nopin}; tap with PIN accepted")


@extra("SO-05", "a security key's counter must go up: an old or copied tap is refused")
def so05():
    w = _pin_world()
    c = _ready_unapproved(w)
    last = w.r.state()["wa_counters"].get("signoff")
    same, _ = _try_approve(w, "signoff", c, counter=last)
    lower, _ = _try_approve(w, "signoff", c, counter=max(1, (last or 2) - 1))
    zero, _ = _try_approve(w, "signoff", c, counter=0)
    up, _ = _try_approve(w, "signoff", c)
    fresh = w.new_referee().state()["wa_counters"]
    bad = all_ok(("there was a counter to beat", bool(last), last),
                 ("same counter refused", bool(same) and "counter" in same, same),
                 ("lower counter refused", bool(lower) and "counter" in lower, lower),
                 ("zero refused", bool(zero) and "counter" in zero, zero),
                 ("a higher counter is accepted", up is None, up),
                 ("re-read keeps the counter", fresh.get("signoff") == w.wa_count["signoff"], fresh))
    return bad or ("PASS-SIM", f"{same}; re-read agrees")


@extra("SO-06", "broken or wrong-kind signatures are refused for security-key and key-file signers alike")
def so06():
    w = World()
    c = _ready_unapproved(w)
    def flip(p):
        s = _tap(w, "signoff", p)
        return s[:-1] + ("0" if s[-1] != "0" else "1")
    flipped, _ = _try_approve(w, "signoff", c, sig=flip)
    keyfile, _ = _try_approve(w, "signoff", c, sig=lambda p: sign(w.keys["signoff"], dict(p, install=w.install)))
    upper, _ = _try_approve(w, "signoff", c, sig=lambda p: _tap(w, "signoff", p).upper().replace("WA1:", "wa1:"))
    parts, _ = _try_approve(w, "signoff", c, sig=lambda p: _tap(w, "signoff", p) + ":00")
    empty, _ = _try_approve(w, "signoff", c, sig=lambda p: "wa1:::")
    n = nonce(); pa = {"gate": "FIXTURE-A", "role": "inspector", "reviewer": "producer", "nonce": n}
    wa_for_file = denied(lambda: w.r.assign_reviewer("helper", "FIXTURE-A", "inspector", "producer", n,
                                                     wa_sign(w.keys["helper"], WA_RP, _canon(dict(pa, install=w.install)).encode(), 1)))
    res = [flipped, keyfile, upper, parts, empty, wa_for_file]
    bad = all_ok(("all six refused by the signature check", all(r and "signature" in r for r in res), res),
                 ("nothing recorded", _nothing_recorded(w, c), ""))
    return bad or ("PASS-SIM", "flipped, key-file, upper-case, extra-part, empty and tap-for-a-key-file signatures all refused")


@extra("SO-07", "only a person signs off: a worker named human_sign_off is refused at setup, and a worker can't register a security key")
def so07():
    rogue = denied(lambda: World(extra_actors={"rogue": {"kind": "worker", "vendor": "claude", "role": "human_sign_off"}}))
    d = tempfile.mkdtemp(dir=SCRATCH)
    r = referee_mod.Referee(os.path.join(d, "ref"), POLICY)
    k = public_hex(secrets.token_bytes(32))
    wa_worker = denied(lambda: r.setup({"bot": attest_actor({"kind": "worker", "vendor": "claude", "role": "builder", "pub_hex": k,
                                                             "signer": "webauthn", "rp_id": WA_RP, "cred_id": "e5" * 32})}))
    w = World()
    c = _ready_unapproved(w)
    helper, _ = _try_approve(w, "helper", c, sig=lambda p: sign(w.keys["helper"], dict(p, install=w.install)))
    bad = all_ok(("worker named human_sign_off refused at setup", bool(rogue) and "hardware security key" in rogue, rogue),
                 ("worker with a security key refused at setup", bool(wa_worker) and "only a person" in wa_worker, wa_worker),
                 ("a person without approval authority can't approve", bool(helper) and "authority" in helper, helper),
                 ("nothing recorded", _nothing_recorded(w, c), ""))
    return bad or ("PASS-SIM", f"{rogue}; {wa_worker}")


@extra("SO-08", "art gates still need the art file (needs_art_ref), and the setting must be true or false")
def so08():
    w = World(policy_edit=_chain)
    w.full_gate_a()
    c, _ = w.build("FIXTURE-B", art_ref="car-v1")
    w.result(c, "FX-3"); w.review(c)
    noart, _ = _try_approve(w, "signoff", c, gate="FIXTURE-B")
    def bad_setting(pol):
        pol["gates"]["FIXTURE-B"]["needs_art_ref"] = "yes"
    malformed = denied(lambda: World(policy_edit=bad_setting))
    def unknown(pol):
        pol["gates"]["FIXTURE-B"]["art_approver"] = "someone"
    unknown_key = denied(lambda: World(policy_edit=unknown))
    pol = json.load(open(POLICY, encoding="utf-8"))
    bad = all_ok(("approval without the art file refused", bool(noart) and "art revision" in noart, noart),
                 ("needs_art_ref = \"yes\" makes the policy malformed", bool(malformed) and "malformed" in malformed, malformed),
                 ("unknown gate setting still refused", bool(unknown_key) and "malformed" in unknown_key, unknown_key),
                 ("shipped art gate uses needs_art_ref", pol["gates"]["FIXTURE-B"].get("needs_art_ref") is True
                  and pol["gates"]["FIXTURE-B"]["required_approvals"] == ["human_sign_off"], pol["gates"]["FIXTURE-B"]),
                 ("every shipped gate has the one approver", all(g.get("required_approvals") == ["human_sign_off"] for g in pol["gates"].values()), ""))
    return bad or ("PASS-SIM", f"{noart}; {malformed}")


@extra("SO-09", "setup refuses malformed security-key settings")
def so09():
    base = {"kind": "human", "vendor": "human", "role": "human_sign_off", "signer": "webauthn", "rp_id": WA_RP, "cred_id": "f6" * 32}
    cases = {
        "unknown signer": dict(base, signer="sms"),
        "no rp_id": {k: v for k, v in base.items() if k != "rp_id"},
        "upper-case rp_id": dict(base, rp_id="Referee.Test"),
        "rp_id without a dot": dict(base, rp_id="localhost"),
        "bad cred_id": dict(base, cred_id="xyz"),
        "require_uv not a bool": dict(base, require_uv="no"),
        "key settings without signer": {k: v for k, v in base.items() if k != "signer"},
    }
    out = []
    for label, a in cases.items():
        d = tempfile.mkdtemp(dir=SCRATCH)
        r = referee_mod.Referee(os.path.join(d, "ref"), POLICY)
        why = denied(lambda: r.setup({"p": dict(a, pub_hex=public_hex(secrets.token_bytes(32)))}))
        out.append((label, bool(why) and "setup refused" in why, why))
    bad = all_ok(*out)
    return bad or ("PASS-SIM", "; ".join(f"{l}: refused" for l, _, _ in out))



# ---------------- Human Sign-Off: one tap for a whole report (batch) ----------------

def _two_ready(w):
    """A FIXTURE-A build and a FIXTURE-C build, both tested and reviewed, neither approved yet."""
    ca = _ready_unapproved(w, "FIXTURE-A")
    cc, _ = w.build("FIXTURE-C")
    w.result(cc, "FX-1"); w.review(cc, who="skeptic")
    return ca, cc


def _item(gate, c, decision="approve"):
    return {"gate": gate, "candidate_id": c, "decision": decision, "nonce": nonce(), "art_ref": None}


def _batch_tap(w, who, items, raw=None, **kw):
    a = w.actors[who]
    w.wa_count[who] = w.wa_count.get(who, 0) + 1
    raw = raw if raw is not None else batch_message(w.install, items)
    tap = wa_sign(w.keys[who], a["rp_id"], raw, kw.pop("counter", w.wa_count[who]), **kw)
    return "wab1:" + raw.hex() + ":" + tap[len("wa1:"):]


def _record(w, who, it, sig):
    return denied(lambda: w.r.record_approval(who, it["gate"], it["candidate_id"], it["decision"], it["nonce"], sig))


def _report(w, who, sig):
    return denied(lambda: w.r.record_approval_batch(who, sig))


def _report_recs(w):
    return [e for e in w.r._read() if e["type"] == "APPROVAL_BATCH"]


@extra("SO-10", "one tap signs a whole report: ticked items approve, unticked items go back (reject), each gate decided on its own")
def so10():
    w = World()
    ca, cc = _two_ready(w)
    items = [_item("FIXTURE-A", ca), _item("FIXTURE-C", cc, "reject")]
    sig = _batch_tap(w, "signoff", items)
    r = _report(w, "signoff", sig)
    w.authorize("FIXTURE-A", ca)
    shut = denied(lambda: w.authorize("FIXTURE-C", cc))
    st = w.new_referee().state()
    bad = all_ok(("the report goes in on one tap", r is None, r),
                 ("as ONE record", len(_report_recs(w)) == 1, len(_report_recs(w))),
                 ("ticked gate opened", "FIXTURE-A" in st["authorized"], st["authorized"]),
                 ("unticked gate stays shut", bool(shut) and "rejected" in shut, shut),
                 ("a fresh re-read accepts the report", st["wa_counters"].get("signoff") == w.wa_count["signoff"], st["wa_counters"]))
    return bad or ("PASS-SIM", f"one tap, one record: A approved and opened, C sent back ({shut})")


@extra("SO-11", "a report tap can't approve anything not on its list, can't be replayed, can't be edited after the tap, and can't be split into single approvals")
def so11():
    w = World()
    ca, cc = _two_ready(w)
    items = [_item("FIXTURE-A", ca)]
    sig = _batch_tap(w, "signoff", items)
    offlist = _record(w, "signoff", dict(_item("FIXTURE-C", cc)), sig)
    single = _record(w, "signoff", items[0], sig)
    ok1 = _report(w, "signoff", sig)
    again = _report(w, "signoff", sig)
    edited_items = [items[0], _item("FIXTURE-C", cc)]
    raw_signed = batch_message(w.install, [_item("FIXTURE-A", ca)])
    tap = _batch_tap(w, "signoff", None, raw=raw_signed)
    forged = "wab1:" + batch_message(w.install, edited_items).hex() + ":" + tap.split(":", 2)[2]
    edited = _report(w, "signoff", forged)
    bad = all_ok(("item not on the list refused", bool(offlist) and "signature" in offlist, offlist),
                 ("a report's item can't go in as a single approval", bool(single) and "recorded whole" in single, single),
                 ("the report accepted", ok1 is None, ok1),
                 ("replay refused", bool(again) and ("already used" in again or "counter" in again), again),
                 ("list edited after the tap refused", bool(edited) and "signature" in edited, edited),
                 ("C never approved", not w.r.state()["approvals"].get(("FIXTURE-C", cc)), ""))
    return bad or ("PASS-SIM", f"{offlist}; {single}; {again}; {edited}")


@extra("SO-12", "a report tap only covers approvals: never an art gate, never a reviewer assignment, never another install")
def so12():
    w = World(policy_edit=_chain)
    w.full_gate_a()
    cb, _ = w.build("FIXTURE-B", art_ref="car-v1")
    w.result(cb, "FX-3"); w.review(cb)
    art_items = [{"gate": "FIXTURE-B", "candidate_id": cb, "decision": "approve", "nonce": nonce(),
                  "art_ref": w.art_sha("car-v1")[0]}]
    art = _report(w, "signoff", _batch_tap(w, "signoff", art_items))
    n = nonce()
    pa = {"gate": "FIXTURE-A", "role": "inspector", "reviewer": "producer", "nonce": n}
    asg = denied(lambda: w.r.assign_reviewer("signoff", "FIXTURE-A", "inspector", "producer", n,
                                             _batch_tap(w, "signoff", [dict(pa)])))
    cc, _ = w.build("FIXTURE-C")
    w.result(cc, "FX-1"); w.review(cc, who="skeptic")
    it = _item("FIXTURE-C", cc)
    fx = _report(w, "signoff", _batch_tap(w, "signoff", None, raw=batch_message("another-install", [it])))
    bad = all_ok(("art gate inside a report refused", bool(art) and "art gate" in art, art),
                 ("assignment by report tap refused", bool(asg) and "signature" in asg, asg),
                 ("report for another install refused", bool(fx) and "another install" in fx, fx),
                 ("art build not approved", not w.r.state()["approvals"].get(("FIXTURE-B", cb)), ""))
    return bad or ("PASS-SIM", f"{art}; {asg}; {fx}")


@extra("SO-13", "an old report tap can't come back after a newer tap (the key's counter must go up)")
def so13():
    w = World()
    ca, cc = _two_ready(w)
    old_sig = _batch_tap(w, "signoff", [_item("FIXTURE-C", cc)])   # tapped first, not recorded yet
    sig = _batch_tap(w, "signoff", [_item("FIXTURE-A", ca)])        # a newer tap
    r = _report(w, "signoff", sig)
    late = _report(w, "signoff", old_sig)
    bad = all_ok(("newer report accepted", r is None, r),
                 ("older report refused after it", bool(late) and "counter" in late, late))
    return bad or ("PASS-SIM", f"{late}")


# ---------------- Human Sign-Off fixes after ChatGPT's FAIL (Nov 29): hardware only, whole reports ----------------

def _fresh_ref(trust_test=True):
    """A new running copy of the referee in its own folder. trust_test=False keeps the shipped Yubico roots."""
    d = tempfile.mkdtemp(dir=SCRATCH)
    tag = secrets.token_hex(6)
    mod = _load(os.path.join(HERE, "referee.py"), f"referee_fresh_{tag}")
    mod.ed25519 = ed25519_mod
    if trust_test:
        trust_test_root(mod)
    return mod, mod.Referee(os.path.join(d, "ref"), POLICY)


def _wa_person(cred="f7" * 32, **kw):
    a = {"kind": "human", "vendor": "human", "role": "human_sign_off", "signer": "webauthn", "rp_id": WA_RP,
         "cred_id": cred, "pub_hex": public_hex(secrets.token_bytes(32))}
    a.update(kw)
    return a


@extra("SO-14", "anyone in an approving role must use a hardware security key: a key file, a worker or a reviewer can't be set up as Human Sign-Off")
def so14():
    _m, r = _fresh_ref()
    keyfile = denied(lambda: r.setup({"p": {"kind": "human", "vendor": "human", "role": "human_sign_off",
                                            "pub_hex": public_hex(secrets.token_bytes(32))}}))
    _m, r2 = _fresh_ref()
    worker = denied(lambda: r2.setup({"bot": {"kind": "worker", "vendor": "claude", "role": "human_sign_off",
                                              "pub_hex": public_hex(secrets.token_bytes(32))}}))
    _m, r3 = _fresh_ref()
    rev = denied(lambda: r3.setup({"rv": {"kind": "reviewer", "vendor": "openai", "role": "human_sign_off",
                                          "pub_hex": public_hex(secrets.token_bytes(32))}}))
    _m, r4 = _fresh_ref()
    good = denied(lambda: r4.setup({"p": attest_actor(_wa_person())}))
    bad = all_ok(("key-file person refused", bool(keyfile) and "hardware security key" in keyfile, keyfile),
                 ("worker refused", bool(worker) and "hardware security key" in worker, worker),
                 ("reviewer refused", bool(rev) and "hardware security key" in rev, rev),
                 ("a person with an attested key is accepted", good is None, good))
    return bad or ("PASS-SIM", f"{keyfile}")


@extra("SO-15", "setup checks the key's factory proof: missing, tampered, wrong key, wrong site, software-made or unpinned root are all refused")
def so15():
    out = []
    def tryset(label, a, trust_test=True, want="setup refused"):
        _m, r = _fresh_ref(trust_test)
        why = denied(lambda: r.setup({"p": a}))
        out.append((label, bool(why) and want in why, why))
    a = _wa_person()
    tryset("no factory proof", dict(a))
    good = attest_actor(dict(a))
    att = bytearray(bytes.fromhex(good["attestation"])); att[-5] ^= 1
    tryset("factory proof changed by one bit", dict(good, attestation=att.hex()))
    tryset("proof made for another key", dict(good, pub_hex=public_hex(secrets.token_bytes(32))))
    tryset("proof made for another credential", dict(good, cred_id="ab" * 32))
    tryset("proof made for another site", dict(good, rp_id="other-referee.test"))
    rogue_d, rogue_pub = _t_key()
    rogue_name = _d_name("Some Software Key Maker")
    att2, cd2 = wa_attest(WA_RP, a["cred_id"], a["pub_hex"], root_d=rogue_d, root_name=rogue_name)
    tryset("software-made key (unknown maker)", dict(a, attestation=att2, client_data=cd2))
    att3, cd3 = wa_attest(WA_RP, a["cred_id"], a["pub_hex"], ou="Something Else")
    tryset("certificate not for authenticator attestation", dict(a, attestation=att3, client_data=cd3))
    att4, cd4 = wa_attest(WA_RP, a["cred_id"], a["pub_hex"], origin="https://evil.example")
    tryset("registration from another origin", dict(a, attestation=att4, client_data=cd4))
    att5, cd5 = wa_attest(WA_RP, a["cred_id"], a["pub_hex"], ctype="webauthn.get")
    tryset("not a registration", dict(a, attestation=att5, client_data=cd5))
    tryset("test-root proof on the shipped referee (Yubico roots only)", dict(good), trust_test=False)
    tryset("huge factory proof", dict(good, attestation="00" * 20000))
    bad = all_ok(*out)
    return bad or ("PASS-SIM", "; ".join(f"{l}: refused" for l, _, _ in out))


@extra("SO-16", "the shipped Yubico roots are real and checked: every pinned intermediate chains to a pinned root, and a changed one doesn't")
def so16():
    m = referee_mod
    roots = [m._parse_cert(r) for r in m._load_pinned(m.YUBICO_ROOTS_B64)]
    inter = [m._parse_cert(x) for x in m._load_pinned(m.YUBICO_INTERMEDIATES_B64)]
    chained = [any(m._cert_signed_by(c, r) for r in roots + inter) for c in inter]
    roots_self = [m._cert_signed_by(r, r) and m._basic_ca(r) is True for r in roots]
    t = dict(inter[3]); t["tbs"] = t["tbs"][:-1] + bytes([t["tbs"][-1] ^ 1])
    forged = any(m._cert_signed_by(t, p) for p in roots + inter)
    bad = all_ok(("3 roots, 5 intermediates pinned", len(roots) == 3 and len(inter) == 5, (len(roots), len(inter))),
                 ("each root signs itself and is a CA", all(roots_self), roots_self),
                 ("each intermediate chains up", all(chained), chained),
                 ("a one-bit change breaks the chain", not forged, forged))
    return bad or ("PASS-SIM", "Yubico roots + intermediates verify with the referee's own RSA check; a changed certificate fails")


@extra("SO-17", "a tap counter of zero is refused (this referee needs keys that count their taps)")
def so17():
    w = World()
    c = _ready_unapproved(w)
    z, n = _try_approve(w, "signoff", c, counter=0)
    ok, _ = _try_approve(w, "signoff", c)
    bad = all_ok(("zero counter refused", bool(z) and "counter" in z, z),
                 ("its one-time number stays unused", n not in w.r.state()["nonces"], ""),
                 ("a counting tap still works", ok is None, ok))
    return bad or ("PASS-SIM", f"{z}")


@extra("SO-18", "a tapped report counts all at once or not at all: one record, no part of it on its own, nothing between its items")
def so18():
    w = World()
    ca, cc = _two_ready(w)
    early, _ = _try_approve(w, "signoff", cc, gate="FIXTURE-C")       # C was approved earlier on its own
    items = [_item("FIXTURE-A", ca), _item("FIXTURE-C", cc, "reject")] # ...and this report sends it back
    sig = _batch_tap(w, "signoff", items)
    part = _record(w, "signoff", items[0], sig)                        # only its first item: refused
    nothing_yet = not w.r.state()["approvals"].get(("FIXTURE-A", ca))
    whole = _report(w, "signoff", sig)
    recs = _report_recs(w)
    st = w.new_referee().state()
    seqs = {a["_seq"] for k in (("FIXTURE-A", ca), ("FIXTURE-C", cc)) for a in st["approvals"].get(k, [])
            if a.get("_receipt")}
    w.authorize("FIXTURE-A", ca)
    shut = denied(lambda: w.authorize("FIXTURE-C", cc))
    bad = all_ok(("earlier single approval of C", early is None, early),
                 ("one item of the report on its own refused", bool(part) and "recorded whole" in part, part),
                 ("so nothing of it counted", nothing_yet, ""),
                 ("the whole report accepted", whole is None, whole),
                 ("as one record", len(recs) == 1, len(recs)),
                 ("both decisions come from that one record", seqs == {recs[0]["seq"]} if recs else False, seqs),
                 ("A opens, C stays shut (its rejection is in)", w.promoted() == 1 and bool(shut) and "rejected" in shut, shut))
    return bad or ("PASS-SIM", f"{part}; one record {recs[0]['seq'] if recs else '?'}")


@extra("SO-19", "a report that can't be recorded whole is refused with nothing written, its one-time numbers and tap left unused")
def so19():
    w = World()
    ca, cc = _two_ready(w)
    ghost = {"gate": "FIXTURE-C", "candidate_id": "c-does-not-exist", "decision": "approve", "nonce": nonce(), "art_ref": None}
    items = [_item("FIXTURE-A", ca), ghost]
    sig = _batch_tap(w, "signoff", items)
    c0 = w.r.state()["wa_counters"].get("signoff")
    why = _report(w, "signoff", sig)
    st = w.new_referee().state()
    fixed = [_item("FIXTURE-A", ca), _item("FIXTURE-C", cc, "reject")]
    ok = _report(w, "signoff", _batch_tap(w, "signoff", fixed))
    bad = all_ok(("report with an impossible item refused", bool(why) and "recorded whole" in why and "item 2" in why, why),
                 ("nothing from it recorded", not st["approvals"].get(("FIXTURE-A", ca)) and not _report_recs(w)[:-1], ""),
                 ("its one-time numbers stay unused", not ({i["nonce"] for i in items} & st["nonces"]), ""),
                 ("the counter did not move", st["wa_counters"].get("signoff") == c0, (c0, st["wa_counters"])),
                 ("a corrected report then goes in", ok is None, ok))
    return bad or ("PASS-SIM", f"{why}")


@extra("SO-20", "taps must come from the key's own site: a null cross-origin flag, a wrong origin or an oversized signature are refused")
def so20():
    w = World()
    c = _ready_unapproved(w)
    def custom(origin="https://" + WA_RP, **extra):
        def make(p):
            w.wa_count["signoff"] += 1
            msg = _canon(dict(p, install=w.install)).encode()
            import base64
            ch = base64.urlsafe_b64encode(hashlib.sha256(msg).digest()).rstrip(b"=").decode()
            cd = dict({"type": "webauthn.get", "challenge": ch, "origin": origin}, **extra)
            cdj = json.dumps(cd, separators=(",", ":")).encode()
            ad = hashlib.sha256(WA_RP.encode()).digest() + bytes([1]) + w.wa_count["signoff"].to_bytes(4, "big")
            s = ed25519_mod.sign(w.keys["signoff"], ad + hashlib.sha256(cdj).digest())
            return "wa1:" + ad.hex() + ":" + cdj.hex() + ":" + s.hex()
        return make
    nul, _ = _try_approve(w, "signoff", c, sig=custom(crossOrigin=None))
    zero, _ = _try_approve(w, "signoff", c, sig=custom(crossOrigin=0))
    other_origin = custom(origin="https://evil.example")
    orig, _ = _try_approve(w, "signoff", c, sig=other_origin)
    huge, _ = _try_approve(w, "signoff", c, sig=lambda p: "wa1:" + "00" * 40000)
    ok, _ = _try_approve(w, "signoff", c)
    bad = all_ok(("cross-origin given as null refused", bool(nul) and "signature" in nul, nul),
                 ("cross-origin given as 0 refused", bool(zero) and "signature" in zero, zero),
                 ("tap from another origin refused", bool(orig) and "signature" in orig, orig),
                 ("oversized signature refused", bool(huge) and "signature" in huge, huge),
                 ("a normal tap still works", ok is None, ok))
    return bad or ("PASS-SIM", "null cross-origin, wrong origin and oversized taps refused")

@extra("SO-21", "items in a report are checked in order, each after the ones before it: a rejection that re-opens a gate makes a later yes there refused, and then nothing of the report is recorded")
def so21():
    def dep(pol):
        pol["gates"]["FIXTURE-E"] = {"title": "test fixture gate E, after A", "requires_gates": ["FIXTURE-A"],
                                     "required_roles": [], "required_tests": ["FX-1"], "needs_review": True,
                                     "required_approvals": ["human_sign_off"], "allowed_actions": ["build", "submit", "test"]}
    w = World(policy_edit=dep)
    ca, _ = w.full_gate_a()
    ce, _ = w.build("FIXTURE-E")
    w.result(ce, "FX-1"); w.review(ce, who="skeptic")
    before = len(w.r.state()["approvals"].get(("FIXTURE-A", ca), []))
    items = [_item("FIXTURE-A", ca, "reject"), _item("FIXTURE-E", ce)]
    why = _report(w, "signoff", _batch_tap(w, "signoff", items))
    st = w.new_referee().state()
    alone = _report(w, "signoff", _batch_tap(w, "signoff", [_item("FIXTURE-E", ce)]))
    bad = all_ok(("report refused at its second item", bool(why) and "item 2" in why, why),
                 ("nothing recorded: A still authorized", "FIXTURE-A" in st["authorized"] and "FIXTURE-A" not in st["stale"], st["authorized"]),
                 ("A's approvals unchanged", len(st["approvals"].get(("FIXTURE-A", ca), [])) == before, before),
                 ("no rejection of A on file", not any(a["decision"] == "reject" for a in st["approvals"].get(("FIXTURE-A", ca), [])), ""),
                 ("the yes for E alone is fine", alone is None, alone))
    return bad or ("PASS-SIM", f"{why}")


@extra("SO-22", "certificate chains: path-length limits, certificate-signing permission, unknown critical extensions, chain length, OIDs and dates are all checked")
def so22():
    m = referee_mod
    rd, rp = _t_key(); rn = _d_name("Chain Test Root")
    def ca(name, pub, issuer_name, issuer_d, **kw):
        return _t_cert(secrets.randbelow(1 << 60) + 2, issuer_name, name, pub, issuer_d, ca=True, **kw)
    def leaf(issuer_name, issuer_d, **kw):
        d, p = _t_key()
        return _t_cert(secrets.randbelow(1 << 60) + 2, issuer_name, _d_name("Chain Test EE", ou="Authenticator Attestation"),
                       p, issuer_d, ca=False, **kw)
    def chain(leaf_der, inters, root=None):
        try:
            return m._chain_ok(m._parse_cert(leaf_der), list(inters), (root or root_der,), (), 2000000000)
        except ValueError:
            return False
    root_der = ca(rn, rp, rn, rd)
    i1d, i1p = _t_key(); i1n = _d_name("Inter One")
    i2d, i2p = _t_key(); i2n = _d_name("Inter Two")
    i3d, i3p = _t_key(); i3n = _d_name("Inter Three")
    one = ca(i1n, i1p, rn, rd)
    one_p0 = ca(i1n, i1p, rn, rd, plen=0)
    two_under = ca(i2n, i2p, i1n, i1d)
    three_under = ca(i3n, i3p, i2n, i2d)
    no_ku = ca(i1n, i1p, rn, rd, ku=None)
    ku_sign_only = ca(i1n, i1p, rn, rd, ku=b"\x07\x80")
    odd_crit = ca(i1n, i1p, rn, rd, extra_ext=(("1.2.3.4.5", True, _d(0x05, b"")),))
    root_p0 = ca(rn, rp, rn, rd, plen=0)
    out = [
        ("leaf <- intermediate <- root accepted", chain(leaf(i1n, i1d), [one]), ""),
        ("leaf <- 2 intermediates <- root accepted", chain(leaf(i2n, i2d), [two_under, one]), ""),
        ("intermediate limited to path length 0 can't sign another CA", not chain(leaf(i2n, i2d), [two_under, one_p0]), ""),
        ("root limited to path length 0 can't sign an intermediate", not chain(leaf(i1n, i1d), [one], root=root_p0), ""),
        ("CA without key usage refused", not chain(leaf(i1n, i1d), [no_ku]), ""),
        ("CA not allowed to sign certificates refused", not chain(leaf(i1n, i1d), [ku_sign_only]), ""),
        ("CA with an unknown critical extension refused", not chain(leaf(i1n, i1d), [odd_crit]), ""),
        ("three intermediates is too long", not chain(leaf(i3n, i3d), [three_under, two_under, one]), ""),
        ("a leaf whose key usage forbids signing is refused at setup",
         "not allowed to sign" in _leaf_ku_problem(m), ""),
        ("OID with a large first arc decodes right", m._der_oid(bytes.fromhex("883703")) == "2.999.3", ""),
    ]
    for label, t, val in [("Feb 31", 0x17, b"240231000000Z"), ("month 13", 0x17, b"241301000000Z"),
                          ("hour 24", 0x17, b"241201240000Z"), ("not digits", 0x17, b"2412010000+0Z"),
                          ("GeneralizedTime for 2024", 0x18, b"20241201000000Z")]:
        try:
            m._cert_time(t, val); refused = False
        except ValueError:
            refused = True
        out.append((f"bad date refused ({label})", refused, val))
    trailing = ca(i1n, i1p, rn, rd, ku=b"\x00\x06")       # keyCertSign + cRLSign with a trailing zero bit
    out.append(("key usage with trailing zero bits refused", not chain(leaf(i1n, i1d), [trailing]), ""))
    rdn = _d_seq(_d(0x31, _d_seq(_d_oid("2.5.4.3"), _d(0x0C, b"b")) + _d_seq(_d_oid("2.5.4.3"), _d(0x0C, b"a"))))
    unsorted = _t_cert(5, rn, rdn, rp, rd, ca=False)
    try:
        m._parse_cert(unsorted); us = False
    except ValueError:
        us = True
    out.append(("a name SET out of DER order refused", us, ""))
    no_c = m._parse_cert(_t_cert(6, rn, _d_seq(_d(0x31, _d_seq(_d_oid("2.5.4.11"), _d(0x0C, b"Authenticator Attestation"))),
                                               _d(0x31, _d_seq(_d_oid("2.5.4.3"), _d(0x0C, b"x")))), rp, rd, ca=False))
    out.append(("attestation subject without country and organization refused", not m._packed_subject_ok(no_c), ""))
    zero = _t_cert(0, rn, _d_name("Zero Serial"), rp, rd, ca=False)
    try:
        m._parse_cert(zero); zs = False
    except ValueError:
        zs = True
    out.append(("serial number 0 refused", zs, ""))
    bad = all_ok(*out)
    return bad or ("PASS-SIM", "path length, key usage, critical extensions, chain length, OID and dates all enforced")

@extra("SO-23", "every install has its own id (a random salt in its start record), so a tap for one install never fits another, even with the same setup and clock")
def so23():
    outs = []
    for _ in range(2):
        m, r = _fresh_ref(True)
        r.now = lambda: 1800000000.0
        r.setup({"p": attest_actor(_wa_person(cred="d4" * 32))})
        outs.append(r)
    ids = [r._read(skip_anchor=True)[0]["hash"] for r in outs]          # the install id is the start record's hash
    salts = [r._read(skip_anchor=True)[0]["body"].get("install_salt") for r in outs]
    bad = all_ok(("same setup, same clock: different install ids", ids[0] != ids[1], ids),
                 ("each start record has its own 32-byte salt", all(isinstance(x, str) and len(x) == 64 for x in salts) and salts[0] != salts[1], salts))
    return bad or ("PASS-SIM", "two identical setups at the same instant got different install ids")


@extra("SO-24", "a kept copy appears whole or not at all: a failed rename leaves nothing under the final name, and a leftover temp file is ignored")
def so24():
    w = World()
    c = _ready_unapproved(w)
    body = {"gate": "FIXTURE-A", "candidate_id": c, "decision": "approve", "nonce": nonce(), "art_ref": None,
            "by": "signoff", "sig": "wa1:00:00:00"}
    real_replace = os.replace
    def broken(a, b):
        raise OSError("simulated crash during rename")
    os.replace = broken
    try:
        why = denied(lambda: w.r._keep_record("APPROVAL", body))
    finally:
        os.replace = real_replace
    final = w.r._receipt_path("APPROVAL", body)
    leftovers = [n for n in os.listdir(w.r.record_store) if n.startswith(w.r.KEPT_TMP)]
    with open(os.path.join(w.r.record_store, w.r.KEPT_TMP + "deadbeef"), "w") as f:
        f.write("half a rec")                       # what a crash mid-write would leave
    later = denied(lambda: w.new_referee().state())
    ok, _ = _try_approve(w, "signoff", c)
    bad = all_ok(("the failed write is refused", bool(why) and "could not be written" in why, why),
                 ("nothing under the final name", not os.path.exists(final), final),
                 ("its temp file cleaned up", not leftovers, leftovers),
                 ("a leftover temp file blocks nothing", later is None, later),
                 ("approvals still go in", ok is None, ok))
    return bad or ("PASS-SIM", f"{why}; temp leftovers ignored")


@extra("SO-25", "a genuine kept report a rule keeps out of the book is applied in NONE of its parts: it holds every gate it names until that person taps again; an unsigned kept rejection is set aside")
def so25():
    w = World()
    ca, cc = _two_ready(w)
    ghost = {"gate": "FIXTURE-A", "candidate_id": "c-does-not-exist", "decision": "approve", "nonce": nonce(), "art_ref": None}
    items = [_item("FIXTURE-C", cc, "reject"), ghost]
    w.r._keep_record("APPROVAL_BATCH", {"by": "signoff", "sig": _batch_tap(w, "signoff", items)})
    st = w.new_referee().state()
    held = [i for i in st["incidents"] if i.get("held")]
    c_failed = bool(st["candidates"][cc].get("failed"))
    c_shut = denied(lambda: w.authorize("FIXTURE-C", cc))
    first, _ = _try_approve(w, "signoff", ca)                 # that person taps again (newer counter)
    w.authorize("FIXTURE-A", ca)
    forged = {"gate": "FIXTURE-C", "candidate_id": cc, "decision": "reject", "nonce": nonce(), "art_ref": None,
              "by": "signoff", "sig": "wa1:" + "00" * 37 + ":7b7d:" + "00" * 64}
    w.r._keep_record("APPROVAL", forged)
    st2 = w.new_referee().state()
    set_aside = [i for i in st2["incidents"] if "set aside" in i.get("what", "")]
    bad = all_ok(("the report is held, on record", len(held) == 1 and held[0]["held"]["gates"] == ["FIXTURE-A", "FIXTURE-C"], held),
                 ("none of it applied (C not failed)", not c_failed and not st["approvals"].get(("FIXTURE-C", cc)), ""),
                 ("no yes at a held gate", bool(c_shut) and "held" in c_shut, c_shut),
                 ("a newer tap by that person lifts the hold", first is None and w.promoted() == 1, first),
                 ("an unsigned kept rejection is set aside, rejects nothing", len(set_aside) == 1 and not st2["candidates"][cc].get("failed"), set_aside))
    return bad or ("PASS-SIM", f"{c_shut}")


@extra("SO-26", "recovery checks the tap first: an authorized build is untouched by a held report; unknown signers, extra fields, bad shapes and deeply nested reports are set aside without a crash")
def so26():
    w = World()
    ca, _ = w.full_gate_a()
    ghost = {"gate": "FIXTURE-C", "candidate_id": "c-does-not-exist", "decision": "approve", "nonce": nonce(), "art_ref": None}
    w.r._keep_record("APPROVAL_BATCH", {"by": "signoff", "sig": _batch_tap(w, "signoff", [_item("FIXTURE-A", ca, "reject"), ghost])})
    st = w.new_referee().state()
    untouched = "FIXTURE-A" in st["authorized"] and "FIXTURE-A" not in st["stale"] and not st["candidates"][ca].get("failed")
    w2 = World()
    a2, c2 = _two_ready(w2)
    w2.r._keep_record("APPROVAL_BATCH", {"by": "nobody", "sig": _batch_tap(w2, "signoff", [_item("FIXTURE-C", c2, "reject")])})
    w2.r._keep_record("APPROVAL", {"gate": "FIXTURE-C", "decision": "reject", "by": "signoff", "sig": "wa1:00:00:00"})
    it = _item("FIXTURE-C", c2, "reject")
    extra = dict(it, by="signoff", sig=_tap(w2, "signoff", it), note="added after the tap")
    w2.r._keep_record("APPROVAL", extra)
    deep = "wab1:" + ("[" * 5000 + "]" * 5000).encode().hex() + ":00:00:00"
    w2.r._keep_record("APPROVAL_BATCH", {"by": "signoff", "sig": deep})
    crash = None
    try:
        st2 = w2.new_referee().state()
    except Exception as e:
        crash, st2 = f"{type(e).__name__}: {e}", None
    aside = [i for i in (st2 or {}).get("incidents", []) if "set aside" in i.get("what", "")]
    held = [i for i in (st2 or {}).get("incidents", []) if i.get("held")]
    ok_c, _ = _try_approve(w2, "signoff", c2, gate="FIXTURE-C")
    bad = all_ok(("a held report leaves an authorized build untouched", untouched, st["authorized"]),
                 ("bad kept files don't crash recovery", crash is None, crash),
                 ("unknown signer, bad shape, extra field and deep nesting all set aside", len(aside) == 4, aside),
                 ("none of them holds or rejects anything", not held and ok_c is None, (held, ok_c)))
    return bad or ("PASS-SIM", "held report applied nothing; four untapped kept files set aside")


@extra("SO-27", "a held gate also holds every gate that rests on it")
def so27():
    def dep(pol):
        pol["gates"]["FIXTURE-E"] = {"title": "test fixture gate E, after A", "requires_gates": ["FIXTURE-A"],
                                     "required_roles": [], "required_tests": ["FX-1"], "needs_review": True,
                                     "required_approvals": ["human_sign_off"], "allowed_actions": ["build", "submit", "test"]}
    w = World(policy_edit=dep)
    ca, _ = w.full_gate_a()
    ce, _ = w.build("FIXTURE-E")
    w.result(ce, "FX-1"); w.review(ce, who="skeptic")
    ok_e, _ = _try_approve(w, "signoff", ce, gate="FIXTURE-E")
    ghost = {"gate": "FIXTURE-C", "candidate_id": "c-does-not-exist", "decision": "approve", "nonce": nonce(), "art_ref": None}
    w.r._keep_record("APPROVAL_BATCH", {"by": "signoff", "sig": _batch_tap(w, "signoff", [_item("FIXTURE-A", ca, "reject"), ghost])})
    w.new_referee().state()
    e_shut = denied(lambda: w.authorize("FIXTURE-E", ce))
    bad = all_ok(("E approved before the held report", ok_e is None, ok_e),
                 ("E can't open while A is held", bool(e_shut) and "FIXTURE-A is held" in e_shut, e_shut))
    return bad or ("PASS-SIM", f"{e_shut}")


@extra("SO-28", "an incident can't invent or hide a person's decision: a hold without a genuine kept tap, a hold whose kept file is gone, or a set-aside of a genuine pending rejection all fail the next read")
def so28():
    def write_incident(w, body):
        es = w.r._read(skip_anchor=True)
        w.r._commit("INCIDENT", body, es)
    out = []
    w = World()
    ca, cc = _two_ready(w)
    write_incident(w, {"what": "made-up hold", "held": {"who": "signoff", "counter": 999, "gates": ["FIXTURE-C"]}})
    why = denied(lambda: w.new_referee().state())
    out.append(("a hold naming no kept tap fails the read", bool(why) and "ALARM" in why, why))
    w2 = World()
    a2, c2 = _two_ready(w2)
    ghost = {"gate": "FIXTURE-A", "candidate_id": "c-does-not-exist", "decision": "approve", "nonce": nonce(), "art_ref": None}
    body = {"by": "signoff", "sig": _batch_tap(w2, "signoff", [_item("FIXTURE-C", c2, "reject"), ghost])}
    w2.r._keep_record("APPROVAL_BATCH", body)
    w2.new_referee().state()                                   # the genuine report is held
    os.remove(w2.r._receipt_path("APPROVAL_BATCH", body))
    why2 = denied(lambda: w2.new_referee().state())
    out.append(("removing the kept tap behind a hold fails the read", bool(why2) and "ALARM" in why2 and "missing" in why2, why2))
    w3 = World()
    a3, c3 = _two_ready(w3)
    it = _item("FIXTURE-C", c3, "reject")
    rj = dict(it, by="signoff", sig=_tap(w3, "signoff", it))
    w3.r._keep_record("APPROVAL", rj)
    name = os.path.basename(w3.r._receipt_path("APPROVAL", rj))
    write_incident(w3, {"what": "quietly set aside", "receipt": name})
    why3 = denied(lambda: w3.new_referee().state())
    out.append(("setting aside a genuine pending rejection fails the read", bool(why3) and "ALARM" in why3, why3))
    bad = all_ok(*out)
    return bad or ("PASS-SIM", "; ".join(str(x[2]) for x in out))


@extra("SO-29", "a hold on file must be exactly one recovery would write: whole-number counter, a rejection in the tap, and a tap the rules refuse; the retry reading can't be steered by names")
def so29():
    def write_incident(w, body):
        w.r._commit("INCIDENT", body, w.r._read(skip_anchor=True))
    def kept(w, typ, body):
        w.r._keep_record(typ, body)
        return os.path.basename(w.r._receipt_path(typ, body))
    out = []
    w = World(); a, c = _two_ready(w)
    it = _item("FIXTURE-C", c, "reject")
    rj = dict(it, by="signoff", sig=_tap(w, "signoff", it))
    nm = kept(w, "APPROVAL", rj)
    ctr = w.wa_count["signoff"]
    write_incident(w, {"what": "float hold", "receipt": nm, "held": {"who": "signoff", "counter": float(ctr), "gates": ["FIXTURE-C"]}})
    why = denied(lambda: w.new_referee().state())
    out.append(("a hold with a non-whole counter fails the read", bool(why) and "ALARM" in why, why))
    w = World(); a, c = _two_ready(w)
    it = _item("FIXTURE-C", c, "approve")
    ap = dict(it, by="signoff", sig=_tap(w, "signoff", it))
    nm = kept(w, "APPROVAL", ap)
    write_incident(w, {"what": "hold on a yes", "receipt": nm, "held": {"who": "signoff", "counter": w.wa_count["signoff"], "gates": ["FIXTURE-C"]}})
    why = denied(lambda: w.new_referee().state())
    out.append(("a hold over a tap with no rejection fails the read", bool(why) and "no rejection" in why, why))
    w = World(); a, c = _two_ready(w)
    it = _item("FIXTURE-C", c, "reject")
    rj = dict(it, by="signoff", sig=_tap(w, "signoff", it))
    nm = kept(w, "APPROVAL", rj)
    write_incident(w, {"what": "hold on a fine rejection", "receipt": nm, "held": {"who": "signoff", "counter": w.wa_count["signoff"], "gates": ["FIXTURE-C"]}})
    why = denied(lambda: w.new_referee().state())
    out.append(("a hold over a rejection the rules would accept fails the read", bool(why) and "would accept" in why, why))
    m = referee_mod.Referee
    out.append(("a name can't erase the missing-art marker",
                m._approval_waits("x (item 2: the referee has no copy of that art revision)"), ""))
    out.append(("a rule refusal is not read as passing",
                not m._approval_waits("the tapped report can't be recorded whole (item 2: unknown candidate); nothing of it was recorded"), ""))
    bad = all_ok(*out)
    return bad or ("PASS-SIM", "; ".join(str(x[2]) for x in out[:3]))


@extra("SO-30", "a hold can't stand over a refusal that was only waiting (a missing art copy), and nothing new goes ahead on a held gate")
def so30():
    w = World(policy_edit=_chain)
    w.full_gate_a()
    cb, _ = w.build("FIXTURE-B", art_ref="car-v1")
    w.result(cb, "FX-3"); w.review(cb)
    art = w.art_sha("car-v1")[0]
    it = {"gate": "FIXTURE-B", "candidate_id": cb, "decision": "reject", "nonce": nonce(), "art_ref": art}
    rj = dict(it, by="signoff", sig=_tap(w, "signoff", it))
    w.r._keep_record("APPROVAL", rj)
    nm = os.path.basename(w.r._receipt_path("APPROVAL", rj))
    st = w.r._replay(w.r._read(skip_anchor=True))           # the state a hold written now would be read against
    away = os.path.join(w.r.art_store, art) + ".away"
    os.rename(os.path.join(w.r.art_store, art), away)      # the art copy missing for a moment
    inc = {"what": "hold over a waiting refusal", "receipt": nm,
           "held": {"who": "signoff", "counter": w.wa_count["signoff"], "gates": ["FIXTURE-B"]}}
    why = denied(lambda: w.r._check_incident_receipt(st, inc, w.r.now(), st["seq"] + 1))
    os.rename(away, os.path.join(w.r.art_store, art))
    w2 = World()
    a2, c2 = _two_ready(w2)
    ghost = {"gate": "FIXTURE-A", "candidate_id": "c-does-not-exist", "decision": "approve", "nonce": nonce(), "art_ref": None}
    w2.r._keep_record("APPROVAL_BATCH", {"by": "signoff", "sig": _batch_tap(w2, "signoff", [_item("FIXTURE-C", c2, "reject"), ghost])})
    w2.new_referee().state()
    new_build = denied(lambda: w2.build("FIXTURE-C"))
    bad = all_ok(("a hold over a waiting refusal fails the read", bool(why) and "only waiting" in why, why),
                 ("no new build at a held gate", bool(new_build) and "held" in new_build, new_build))
    return bad or ("PASS-SIM", f"{why}; {new_build}")


@extra("SO-31", "while a gate is held no PASS can be filed there (a test PASS or a review PASS), a failed review still is; and a hold over a rejection the write's content check refused is accepted on the next read")
def so31():
    w = World()
    ca, cc = _two_ready(w)
    c2, _ = w.build("FIXTURE-C", "later")
    ghost = {"gate": "FIXTURE-A", "candidate_id": "c-does-not-exist", "decision": "approve", "nonce": nonce(), "art_ref": None}
    w.r._keep_record("APPROVAL_BATCH", {"by": "signoff", "sig": _batch_tap(w, "signoff", [_item("FIXTURE-C", cc, "reject"), ghost])})
    w.new_referee().state()
    p = denied(lambda: w.result(c2, "FX-1"))
    rv = denied(lambda: w.review(c2, who="skeptic"))
    rf = denied(lambda: w.review(c2, who="skeptic", verdict="FAIL"))
    w2 = World()
    a2, c3 = _two_ready(w2)
    it = {"gate": "FIXTURE-C", "candidate_id": c3, "decision": "reject", "nonce": "password=hunter2-abcdefgh", "art_ref": None}
    rj = dict(it, by="signoff", sig=_tap(w2, "signoff", it))
    w2.r._keep_record("APPROVAL", rj)
    first = denied(lambda: w2.new_referee().state())
    again = denied(lambda: w2.new_referee().state())
    held = [i for i in w2.r.state()["incidents"] if i.get("held")] if first is None and again is None else []
    bad = all_ok(("a test PASS at a held gate refused", bool(p) and "held" in p, p),
                 ("a review PASS at a held gate refused", bool(rv) and "held" in rv, rv),
                 ("a failed review still taken", rf is None, rf),
                 ("a rejection the content check refused is held, and the next reads accept it", first is None and again is None and len(held) == 1, (first, again, held)))
    return bad or ("PASS-SIM", f"{p}")


@extra("SO-32", "the board shows a held gate, and every gate resting on it, as HELD (even when it was authorized before)")
def so32():
    def dep(pol):
        pol["gates"]["FIXTURE-E"] = {"title": "test fixture gate E, after A", "requires_gates": ["FIXTURE-A"],
                                     "required_roles": [], "required_tests": ["FX-1"], "needs_review": True,
                                     "required_approvals": ["human_sign_off"], "allowed_actions": ["build", "submit", "test"]}
    w = World(policy_edit=dep)
    ca, _ = w.full_gate_a()
    ghost = {"gate": "FIXTURE-C", "candidate_id": "c-does-not-exist", "decision": "approve", "nonce": nonce(), "art_ref": None}
    w.r._keep_record("APPROVAL_BATCH", {"by": "signoff", "sig": _batch_tap(w, "signoff", [_item("FIXTURE-A", ca, "reject"), ghost])})
    b = w.new_referee().board()
    line = {l.split(":", 1)[0]: l for l in b.splitlines()}
    bad = all_ok(("A shows Authorized, HELD", "Authorized, HELD" in line.get("FIXTURE-A", ""), line.get("FIXTURE-A")),
                 ("E (rests on A) shows HELD", "HELD" in line.get("FIXTURE-E", ""), line.get("FIXTURE-E")),
                 ("C (named in the report) shows HELD", "HELD" in line.get("FIXTURE-C", ""), line.get("FIXTURE-C")))
    return bad or ("PASS-SIM", line.get("FIXTURE-A", ""))



def _leaf_ku_problem(m):
    """Setup with a factory leaf whose key usage leaves out digitalSignature -> the reason."""
    a = _wa_person()
    leaf_d, leaf_pub = _t_key()
    leaf = _t_cert(secrets.randbelow(1 << 60) + 2, TEST_ROOT_NAME, _d_name("Test Key EE", ou="Authenticator Attestation"),
                   leaf_pub, _TEST_ROOT_D, ca=False, aaguid=TEST_AAGUID, ku=b"\x02\x04")
    cred = bytes.fromhex(a["cred_id"])
    cose = {1: 1, 3: -8, -1: 6, -2: bytes.fromhex(a["pub_hex"])}
    ad = (hashlib.sha256(WA_RP.encode()).digest() + bytes([0x41]) + (0).to_bytes(4, "big") + TEST_AAGUID
          + len(cred).to_bytes(2, "big") + cred + _cbor(cose))
    cdj = json.dumps({"type": "webauthn.create", "challenge": "dGVzdA", "origin": "https://" + WA_RP},
                     separators=(",", ":")).encode()
    sig = _t_sign(leaf_d, ad + hashlib.sha256(cdj).digest())
    att = _cbor({"fmt": "packed", "attStmt": {"alg": -7, "sig": sig, "x5c": [leaf]}, "authData": ad}).hex()
    _mod, r = _fresh_ref(True)
    return str(denied(lambda: r.setup({"p": dict(a, attestation=att, client_data=cdj.hex())})))



# ---------------- Phase One: Referee In-Flight -- tapped job cards (v0.40) ----------------

def _jc_world(**kw):
    """The rulebook's job template rests on FIXTURE-A here (L0 needs the real 55); its base check is FX-2."""
    def edit(pol):
        pol["job_template"]["requires_gates"] = ["FIXTURE-A"]
        pol["job_template"]["required_tests"] = ["FX-2"]
        if kw.get("edit"):
            kw["edit"](pol)
    return World(policy_edit=edit)


def _targets(*names):
    return [{"name": n, "sha256": sha256_hex(n.encode())} for n in names]


def _card(w, job, title="first job", targets=None, who="signoff", sig=None, n=None, reviewers=None):
    n = n or nonce()
    tg = targets if targets is not None else _targets("item_01.bin", "item_02.bin")
    rv = reviewers if reviewers is not None else {"inspector": "producer"}
    p = {"job": job, "title": title, "targets": tg, "reviewers": rv, "nonce": n}
    s = sig(p) if callable(sig) else (sig or w.sig(who, p))
    why = denied(lambda: w.r.add_job_card(who, job, title, tg, rv, n, s))
    if why is None:
        w.save_anchor()
    return why, n


def _cite_card(w, job, label=None):
    """Put the card's target list where a builder hands over its art file; returns the label to cite."""
    label = label or f"card-{job}"
    path = os.path.join(w.d, "art", f"{label}.png")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, "wb").write(w.r.job_manifest(job))
    return label


def _job_build(w, job, tag="j"):
    c, _ = w.build(job, tag, art_ref=_cite_card(w, job))
    return c


@extra("JC-01", "In-Flight: one tap opens a job from the template (targets locked, inspector assigned); it runs the whole gate and the rule file never changes")
def jc01():
    w = _jc_world()
    pol_before = sha256_hex(open(w.policy_path, "rb").read())
    why, n = _card(w, "JOB-ALPHA")
    st = w.r.state()
    g = st["policy"]["gates"].get("JOB-ALPHA", {})
    early = denied(lambda: w.grant("builder", "JOB-ALPHA", ["build", "submit"]))
    c0, _ = w.ready_a(); w.authorize("FIXTURE-A", c0)
    c = _job_build(w, "JOB-ALPHA")                     # no separate assignment tap: the card assigned the inspector
    w.result(c, "FX-2"); w.review(c)
    no_tap = denied(lambda: w.authorize("JOB-ALPHA", c))
    lbl = _cite_card(w, "JOB-ALPHA")
    w.approve("signoff", "JOB-ALPHA", c, art_ref=lbl); w.authorize("JOB-ALPHA", c)
    st2 = w.new_referee().state()
    bad = all_ok(("card accepted", why is None, why),
                 ("gate built from the template", g.get("requires_gates") == ["FIXTURE-A"] and g.get("required_tests") == ["FX-2"]
                  and g.get("needs_review") is True and g.get("required_approvals") == ["human_sign_off"]
                  and g.get("title") == "first job" and g.get("needs_art_ref") is True, g),
                 ("targets locked on the card", w.r.job_card("JOB-ALPHA")["targets"] == _targets("item_01.bin", "item_02.bin"), ""),
                 ("the card assigned the inspector", st["assigned"].get(("JOB-ALPHA", "inspector")) == "producer", st["assigned"]),
                 ("no work before the prerequisite", bool(early) and "FIXTURE-A" in early, early),
                 ("no yes without the person's tap", bool(no_tap) and "human_sign_off" in no_tap, no_tap),
                 ("job authorized, fresh re-read agrees", "JOB-ALPHA" in st2["authorized"] and "JOB-ALPHA" in st2["jobs"], list(st2["authorized"])),
                 ("board shows the job", "JOB-ALPHA: Authorized" in w.r.board(), w.r.board()),
                 ("rule file untouched", sha256_hex(open(w.policy_path, "rb").read()) == pol_before, ""),
                 ("card nonce spent", n in st2["nonces"], ""))
    return bad or ("PASS-SIM", "tapped card opened JOB-ALPHA from the template; full gate ran; rule file unchanged")


@extra("JC-02", "In-Flight: only a person's security-key tap opens a job, for exactly that card; bad names, repeats, edits, targets and reviewers are refused with nothing written; a same-card retry is not written twice")
def jc02():
    w = _jc_world()
    worker, _ = _card(w, "JOB-A", who="builder")
    helper, _ = _card(w, "JOB-A2", who="helper")
    other, n1 = _card(w, "JOB-B", sig=lambda p: w.sig("signoff", dict(p, title="something else")))
    swapped, _ = _card(w, "JOB-C", sig=lambda p: w.sig("signoff", dict(p, targets=_targets("other.bin"))))
    name, _ = _card(w, "ALPHA")
    long_, _ = _card(w, "JOB-" + "x" * 60)
    empty, _ = _card(w, "JOB-D", targets=[])
    badsha, _ = _card(w, "JOB-E", targets=[{"name": "a", "sha256": "nope"}])
    extra_f, _ = _card(w, "JOB-F", targets=[{"name": "a", "sha256": "0" * 64, "why": "x"}])
    twice, _ = _card(w, "JOB-G", targets=_targets("a.bin", "A.bin"))
    fold, _ = _card(w, "JOB-G2", targets=_targets("straße.bin", "STRASSE.bin"))
    notitle, _ = _card(w, "JOB-I", title="")
    norev, _ = _card(w, "JOB-K", reviewers={})
    badrev, _ = _card(w, "JOB-L", reviewers={"inspector": "builder"})
    under, _ = _card(w, "JOB-_under")
    ok, n2 = _card(w, "JOB-ALPHA")
    tg = _targets("item_01.bin", "item_02.bin")
    p = {"job": "JOB-ALPHA", "title": "first job", "targets": tg, "reviewers": {"inspector": "producer"}, "nonce": n2}
    lines_before = len(w.lines())
    orig = w.r.job_card("JOB-ALPHA")["sig"]
    retry = denied(lambda: w.r.add_job_card("signoff", "JOB-ALPHA", "first job", tg, {"inspector": "producer"}, n2, orig))
    lines_after = len(w.lines())
    forged_retry = denied(lambda: w.r.add_job_card("signoff", "JOB-ALPHA", "first job", tg, {"inspector": "producer"}, n2,
                                                   "wa1:00"))
    again, _ = _card(w, "JOB-ALPHA", targets=_targets("item_09.bin"))
    case, _ = _card(w, "JOB-alpha")
    replay = denied(lambda: w.r.add_job_card("signoff", "JOB-NEW", "first job", _targets("x"), {"inspector": "producer"}, n2,
        w.sig("signoff", {"job": "JOB-NEW", "title": "first job", "targets": _targets("x"),
                          "reviewers": {"inspector": "producer"}, "nonce": n2})))
    st = w.new_referee().state()
    bad = all_ok(("a worker can't open a job", bool(worker) and "human" in worker, worker),
                 ("a person with no authority can't", bool(helper) and "authority" in helper, helper),
                 ("a tap for another card refused", bool(other) and "signature" in other, other),
                 ("swapped targets refused", bool(swapped) and "signature" in swapped, swapped),
                 ("name must start JOB-", bool(name) and "JOB-" in name, name),
                 ("over-long name refused", bool(long_) and "JOB-" in long_, long_),
                 ("a name may start with _ after JOB-", under is None, under),
                 ("no targets refused", bool(empty) and "targets" in empty, empty),
                 ("bad fingerprint refused", bool(badsha) and "sha256" in badsha, badsha),
                 ("extra target field refused", bool(extra_f) and "sha256" in extra_f, extra_f),
                 ("same target twice refused", bool(twice) and "twice" in twice, twice),
                 ("same target in any letter case refused", bool(fold) and "twice" in fold, fold),
                 ("title required", bool(notitle) and "title" in notitle, notitle),
                 ("reviewer required", bool(norev) and "reviewer" in norev, norev),
                 ("reviewer must be a registered inspector", bool(badrev) and "not a registered inspector" in badrev, badrev),
                 ("good card accepted", ok is None, ok),
                 ("the same card again is not written twice", retry is None and lines_after == lines_before, retry),
                 ("a retry with another signature is not taken as the card", bool(forged_retry), forged_retry),
                 ("a card can't be changed", bool(again) and "already exists" in again, again),
                 ("or reused in other letter case", bool(case) and "already exists" in case, case),
                 ("one-time number can't be reused", bool(replay) and "already used" in replay, replay),
                 ("only the good cards are in the book", sorted(st["jobs"]) == ["JOB-ALPHA", "JOB-_under"], sorted(st["jobs"])),
                 ("forged taps logged", len(w.incidents("signature")) >= 2, w.incidents("signature")))
    return bad or ("PASS-SIM", "only an exact tapped card opens a job; every bad card refused, nothing written twice")


@extra("JC-03", "In-Flight: the rule file can't name JOB- gates, rest a gate on one, or weaken the job template")
def jc03():
    out = []
    def try_edit(label, f):
        try:
            _jc_world(edit=f)
            out.append((label, "setup accepted"))
        except Exception as e:
            out.append((label, None) if "policy" in str(e).lower() or "malformed" in str(e).lower() else (label, f"{type(e).__name__}: {e}"))
    def g(pol):
        pol["gates"]["JOB-SNEAK"] = dict(pol["gates"]["FIXTURE-C"])
    def g2(pol):
        pol["gates"]["job-sneak"] = dict(pol["gates"]["FIXTURE-C"])
    def g3(pol):
        pol["gates"]["FIXTURE-C"]["requires_gates"] = ["JOB-LATER"]
    try_edit("JOB- gate in the rule file", g)
    try_edit("job- gate in any letter case", g2)
    try_edit("a rulebook gate resting on a job", g3)
    try_edit("no review", lambda p: p["job_template"].update(needs_review=False))
    try_edit("no tap", lambda p: p["job_template"].update(required_approvals=[]))
    try_edit("no prerequisite", lambda p: p["job_template"].update(requires_gates=[]))
    try_edit("missing prerequisite", lambda p: p["job_template"].update(requires_gates=["NOPE"]))
    try_edit("template has no base checks", lambda p: p["job_template"].update(required_tests=[]))
    try_edit("template drops the card citation", lambda p: p["job_template"].update(needs_art_ref=False))
    try_edit("unknown template setting", lambda p: p["job_template"].update(skip_checks=True))
    wrong = [f"{l}: {r}" for l, r in out if r is not None]
    return ("FAIL", "; ".join(wrong)) if wrong else ("PASS-SIM", "every weakened rule file refused at setup")


@extra("JC-04", "In-Flight: with no job template in the rule file, job cards are off")
def jc04():
    w = World(policy_edit=lambda pol: pol.pop("job_template", None))
    why, _ = _card(w, "JOB-ALPHA")
    st = w.r.state()
    bad = all_ok(("card refused", bool(why) and "job cards are off" in why, why),
                 ("nothing opened", not st["jobs"] and "JOB-ALPHA" not in st["policy"]["gates"], ""))
    return bad or ("PASS-SIM", why)


@extra("JC-05", "In-Flight: when the prerequisite is re-opened every job on it goes stale; new targets need a new card, which is its own gate")
def jc05():
    w = _jc_world()
    c0, _ = w.ready_a(); w.authorize("FIXTURE-A", c0)
    _card(w, "JOB-ALPHA")
    c = _job_build(w, "JOB-ALPHA"); w.result(c, "FX-2"); w.review(c)
    w.approve("signoff", "JOB-ALPHA", c, art_ref=_cite_card(w, "JOB-ALPHA")); w.authorize("JOB-ALPHA", c)
    _card(w, "JOB-BETA", targets=_targets("item_03.bin"))
    w.r.invalidate("FIXTURE-A", "rule review")
    w.save_anchor()
    st = w.new_referee().state()
    shut = denied(lambda: w.grant("builder", "JOB-BETA", ["build", "submit"]))
    bad = all_ok(("the job went stale with its prerequisite", "JOB-ALPHA" in st["stale"], st["stale"]),
                 ("the new card is its own gate", "JOB-BETA" in st["jobs"] and "JOB-BETA" not in st["authorized"], ""),
                 ("no work while the prerequisite is open", bool(shut), shut),
                 ("board shows it", "JOB-ALPHA: Stale" in w.r.board(), w.r.board()))
    return bad or ("PASS-SIM", "re-opening the prerequisite re-opens every job on it; each card is its own gate")


@extra("JC-06", "In-Flight: a job build and its final tap must cite that job's own card; another card, a plain art file or none is refused")
def jc06():
    w = _jc_world()
    c0, _ = w.ready_a(); w.authorize("FIXTURE-A", c0)
    _card(w, "JOB-ALPHA"); _card(w, "JOB-BETA", targets=_targets("item_03.bin"))
    none_ = denied(lambda: w.build("JOB-ALPHA", "n"))
    plain = denied(lambda: w.build("JOB-ALPHA", "p", art_ref="sheet"))
    beta = denied(lambda: w.build("JOB-ALPHA", "b", art_ref=_cite_card(w, "JOB-BETA")))
    c = _job_build(w, "JOB-ALPHA"); w.result(c, "FX-2"); w.review(c)
    wrong_tap, _ = _try_approve(w, "signoff", c, gate="JOB-ALPHA", art_ref=w.art_sha(_cite_card(w, "JOB-BETA"))[0])
    no_ref, _ = _try_approve(w, "signoff", c, gate="JOB-ALPHA")
    w.approve("signoff", "JOB-ALPHA", c, art_ref=_cite_card(w, "JOB-ALPHA")); w.authorize("JOB-ALPHA", c)
    bad = all_ok(("no card cited refused", bool(none_), none_),
                 ("a plain art file refused", bool(plain) and "card" in plain, plain),
                 ("another job's card refused", bool(beta) and "card" in beta, beta),
                 ("a final tap citing another card refused", bool(wrong_tap), wrong_tap),
                 ("a final tap citing nothing refused", bool(no_ref), no_ref),
                 ("its own card goes through", "JOB-ALPHA" in w.r.state()["authorized"], ""))
    return bad or ("PASS-SIM", "builds and final taps are bound to their own job card")


@extra("JC-07", "In-Flight: a job's reviewers are set only by its card; at a rulebook gate an assignment needs a tap with approval authority; a tap on a job card does not lift or overtake a hold, a decision naming the gate does")
def jc07():
    w = _jc_world()
    _card(w, "JOB-ALPHA")
    at_job = denied(lambda: w.assign("JOB-ALPHA", "inspector", "gemini_rev"))
    helper = denied(lambda: w.assign("FIXTURE-C", "skeptic", "skeptic", by="helper"))
    ca, cc = _two_ready(w)
    w.r._keep_record("APPROVAL_BATCH", {"by": "signoff", "sig": _batch_tap(w, "signoff", [_item("FIXTURE-C", cc, "reject"),
                     {"gate": "FIXTURE-A", "candidate_id": "c-none", "decision": "approve", "nonce": nonce(), "art_ref": None}])})
    w.new_referee().state()
    _card(w, "JOB-BETA", targets=_targets("item_03.bin"))       # a newer tap, but no decision at FIXTURE-C
    still = denied(lambda: w.authorize("FIXTURE-C", cc))
    first, _ = _try_approve(w, "signoff", ca)                  # a decision naming FIXTURE-A lifts A's hold
    still_c = denied(lambda: w.authorize("FIXTURE-C", cc))
    # a kept rejection, then an unrelated tap: the rejection is not overtaken, it holds its gate
    w2 = _jc_world()
    a2, c2 = _two_ready(w2)
    it = _item("FIXTURE-C", c2, "reject")
    kept = dict(it, by="signoff", sig=_tap(w2, "signoff", it))
    _card(w2, "JOB-GAMMA")
    w2.r._keep_record("APPROVAL", kept)
    st2 = w2.new_referee().state()
    bad = all_ok(("no reassignment at a job", bool(at_job) and "card" in at_job, at_job),
                 ("a person without authority can't assign", bool(helper) and "authority" in helper, helper),
                 ("a job card tap does not lift the hold", bool(still) and "held" in still, still),
                 ("a decision naming A lifts A's hold", first is None, first),
                 ("C stays held until decided", bool(still_c) and "held" in still_c, still_c),
                 ("a job card tap does not overtake a kept rejection", bool(st2["candidates"][c2].get("failed"))
                  or any(i.get("held") for i in st2["incidents"]), st2["incidents"]))
    return bad or ("PASS-SIM", "reviewers fixed by the card; holds lift only on a decision naming the gate")


@extra("JC-08", "In-Flight: the person holding a gate can release the hold with a tap naming it; nobody else can; a kept rejection citing another card never holds a job; a record body carrying the referee's sequence field fails the read")
def jc08():
    w = World()
    ca, cc = _two_ready(w)
    w.r._keep_record("APPROVAL_BATCH", {"by": "signoff", "sig": _batch_tap(w, "signoff", [_item("FIXTURE-C", cc, "reject"),
                     {"gate": "FIXTURE-A", "candidate_id": "c-none", "decision": "approve", "nonce": nonce(), "art_ref": None}])})
    w.new_referee().state()
    held_c = next(i["held"]["counter"] for i in w.r.state()["incidents"] if i.get("held"))
    def rel(who, gate, hc=None):
        n = nonce(); hc = held_c if hc is None else hc
        return denied(lambda: w.r.release_hold(who, gate, hc, n, w.sig(who, {"gate": gate, "held_counter": hc, "nonce": n})))
    wrong_c = rel("signoff", "FIXTURE-C", held_c + 50)
    other = rel("signoff_backup", "FIXTURE-C")
    helper = rel("helper", "FIXTURE-C")
    free = rel("signoff", "FIXTURE-B")
    ok = rel("signoff", "FIXTURE-C")
    after = denied(lambda: w.r.release_hold("signoff", "FIXTURE-C", held_c, nonce(), "wa1:00"))
    st = w.new_referee().state()
    c_open = denied(lambda: w.r._not_held(st, "FIXTURE-C"))
    # a kept job rejection citing another card
    j = _jc_world()
    c0, _ = j.ready_a(); j.authorize("FIXTURE-A", c0)
    _card(j, "JOB-ALPHA"); _card(j, "JOB-BETA", targets=_targets("item_03.bin"))
    cj = _job_build(j, "JOB-ALPHA"); j.result(cj, "FX-2"); j.review(cj)
    it = {"gate": "JOB-ALPHA", "candidate_id": cj, "decision": "reject", "nonce": nonce(),
          "art_ref": j.art_sha(_cite_card(j, "JOB-BETA"))[0]}
    j.r._keep_record("APPROVAL", dict(it, by="signoff", sig=_tap(j, "signoff", it)))
    stj = j.new_referee().state()
    not_held = j.r._held(stj, "JOB-ALPHA") is None and not stj["candidates"][cj].get("failed")
    # a stored record whose body carries _seq
    t = World()
    c1, _ = t.ready_a()
    def add_seq(lines):
        e = json.loads(lines[-1]); e["body"]["_seq"] = 999
        return lines[:-1] + [json.dumps(e)]
    t.tamper(add_seq)
    caught = denied(lambda: t.new_referee().state())
    bad = all_ok(("another key can't release", bool(other), other),
                 ("a person without authority can't", bool(helper), helper),
                 ("nothing to release where nothing is held", bool(free) and "not held" in free, free),
                 ("a release must name the held decision", bool(wrong_c) and "not held by that decision" in wrong_c, wrong_c),
                 ("the holder releases with a tap", ok is None, ok),
                 ("the released gate needs a fresh yes", "FIXTURE-C" in st["stale"], st["stale"]),
                 ("job build ids carry the card", cj.endswith("-J" + j.r.state()["policy"]["gates"]["JOB-ALPHA"]["job_card_sha256"]), cj),
                 ("the gate is free after the release", c_open is None, c_open),
                 ("a kept rejection for another card holds nothing", not_held, [i for i in stj["incidents"]]),
                 ("a body with a sequence field fails the read", bool(caught), caught))
    return bad or ("PASS-SIM", "hold release needs the holder's tap; wrong-card rejections are set aside; raw _seq refused")


EXPECTED_EXTRA = ["R2-01", "R2-02", "R2-04", "R2-08", "R2-09", "R2-12", "R2-15", "R2-16",
                  "R3-01", "R3-02", "R3-03", "R3-04", "R3-05", "R3-07", "R3-08", "R3-09", "R3-10", "R3-11",
                  "R4-01", "R4-02", "R4-03", "R2-06", "R5-01", "R5-02", "R5-03", "R5-04", "R5-05",
                  "R6-01", "R6-02", "R6-03", "R6-04", "R6-05", "R6-06", "R7-01", "R7-02", "R7-03",
                  "R10-01", "R10-02", "R10-03", "R10-04", "R10-05", "R10-06",
                  "R11-01", "R11-02", "R11-03", "R11-04", "R11-05",
                  "R12-01", "R12-02", "R12-03", "R12-04", "R12-05", "R12-06",
                  "R13-01", "R13-02", "R13-03", "R14-01", "R14-02", "R14-03", "R14-04",
                  "R15-01", "R15-02", "R15-03", "R15-04", "R15-05", "R15-06",
                  "R16-01", "R16-02", "R16-03", "R16-04", "R16-05", "R16-06", "R16-07",
                  "SEC-01", "SEC-02", "SEC-03",
                  "R17-01", "R17-02", "R17-03", "R17-04", "R17-05", "R17-06",
                  "R18-01", "R18-02", "R18-03", "R18-04", "R18-05", "R18-06", "R18-07",
                  "R19-01", "R19-02", "R19-03", "R19-04", "R19-05", "R19-06", "R19-07", "R19-08",
                  "R20-01", "R20-02", "R20-03", "R20-04", "R20-05", "R20-06", "R20-07", "R20-08",
                  "R21-01", "R21-02", "R21-03", "R22-01", "R22-02", "R22-03", "R23-01", "R23-02", "R24-01", "R24-02", "R24-03", "R24-04", "R25-01", "R25-02", "R25-03", "R25-04", "R25-05", "R25-06", "R25-07", "R26-01", "R26-02", "R26-03", "R26-04", "R26-05", "R26-06", "R27-01", "R27-02", "R27-03", "R27-04", "R27-05",
                  "SO-01", "SO-02", "SO-03", "SO-04", "SO-05", "SO-06", "SO-07", "SO-08", "SO-09",
                  "SO-10", "SO-11", "SO-12", "SO-13",
                  "SO-14", "SO-15", "SO-16", "SO-17", "SO-18", "SO-19", "SO-20", "SO-21", "SO-22", "SO-23", "SO-24", "SO-25", "SO-26", "SO-27", "SO-28", "SO-29", "SO-30", "SO-31", "SO-32",
                  "JC-01", "JC-02", "JC-03", "JC-04", "JC-05", "JC-06", "JC-07", "JC-08"]


def run_extra():
    out = []
    for eid, (what, f) in EXTRA.items():
        try:
            status, note = f()
        except SetupFailed:
            raise
        except Exception as e:
            status, note = "FAIL", f"crashed: {type(e).__name__}: {e}"
        out.append((eid, status, f"{what} -> {note}"))
    return out


def coverage_problems(pol, ran, ex):
    """Prove the run is the approved 55 cases, each once, each with an allowed outcome,
    plus every regression check -- against this file's own fixed list, not the manifest."""
    probs = []
    ids = [c.get("case_id") for c in pol.get("cases", [])]
    if ids != APPROVED_CASES:
        probs.append("the manifest's cases are not exactly the 55 approved cases, in order")
    if pol.get("case_count") != len(APPROVED_CASES):
        probs.append(f"manifest case_count is {pol.get('case_count')}, not {len(APPROVED_CASES)}")
    if [r[0] for r in ran] != APPROVED_CASES:
        probs.append("the cases run are not exactly the 55 approved cases, in order")
    if set(C) != set(APPROVED_CASES):
        probs.append(f"checks registered don't match the approved list: extra {sorted(set(C) - set(APPROVED_CASES))}, missing {sorted(set(APPROVED_CASES) - set(C))}")
    for cid, status, _ in ran:
        allowed = {"PROCESS"} if cid in PROCESS_ONLY else ({"DETECTED-SIM"} if cid in DETECT_ONLY else {"PASS-SIM"})
        if status not in allowed:
            probs.append(f"{cid} returned {status}, allowed: {sorted(allowed)}")
    if [e[0] for e in ex] != EXPECTED_EXTRA:
        probs.append("regression checks run don't match the expected list")
    for eid, status, _ in ex:
        if status not in ("PASS-SIM", "DETECTED-SIM"):
            probs.append(f"{eid} returned {status}")
    return probs


def main():
    try:
        t = tempfile.mkdtemp(dir=SCRATCH); shutil.rmtree(t)
    except OSError as e:
        print(json.dumps({"setup_failed": f"no writable temp folder: {e}. Set REFEREE_SCRATCH."}))
        return 2
    pol = json.load(open(POLICY, encoding="utf-8"))
    out = []
    for cid in APPROVED_CASES:
        f = C.get(cid)
        if not f:
            out.append((cid, "NOT COVERED", "no simulator check written"))
            continue
        try:
            status, note = f(cid)
        except SetupFailed as e:
            print(json.dumps({"setup_failed": str(e)}))
            return 2
        except Exception as e:
            status, note = "FAIL", f"crashed: {type(e).__name__}: {e}"
        out.append((cid, status, note))
    counts = {}
    for _, s, _ in out:
        counts[s] = counts.get(s, 0) + 1
    print(json.dumps({"counts": counts, "total": len(out)}))
    for row in out:
        print("\t".join(row))
    ex = run_extra()
    ex_fail = sum(1 for _, s, _ in ex if s == "FAIL")
    print(json.dumps({"regression": {"total": len(ex), "fail": ex_fail}}))
    for row in ex:
        print("\t".join(row))
    cov = coverage_problems(pol, out, ex)
    print(json.dumps({"coverage": "complete" if not cov else cov, "approved_list_sha256": check_list_fingerprint()}))
    bad = counts.get("FAIL", 0) + counts.get("NOT COVERED", 0) + ex_fail + len(cov)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
