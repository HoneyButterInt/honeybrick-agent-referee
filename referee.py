"""
REFEREE: a sign-off gate for AI agent pipelines (v1.12)

Standard library only. Nothing to download.

What it does (plain words):
- Keeps one record book (ledger). Every line is chained to the one before
  and stamped with the referee's key. Edit any line and the chain breaks.
- Only the referee can open a gate. A worker's "it passed" counts for nothing.
- People, workers, the test runner and reviewers sign with their OWN private
  keys. The book holds only PUBLIC keys. Every signature names this install
  and carries a one-time number.
- The referee opens and fingerprints the build, the raw test logs, the
  packaged dependencies, the held-out fixtures and its own program files.
- EVERY record is checked by the same rules when it is written AND every time
  the book is re-read. A record written around the checks fails the read.
- Builds, logs, art files, notes and reasons are refused if they look like they
  hold a password, key or token (UTF-16 and archives included).
- Human Sign-Off (v1.11): every human approval comes from ONE approver role,
  human_sign_off, and MUST be a tap on a hardware security key (FIDO2, Ed25519).
  At setup the key's factory certificate is checked against pinned Yubico roots,
  so a key made by software is refused. Each tap is checked for this exact
  record, this referee and its site, a person present, a PIN if required, and a
  counter that only goes up (zero refused). No personal names. One tap can sign
  a whole report of approvals (each item approve or reject); a report is ONE
  record: every item counts, or none of it does. Art
  approvals and rule changes are always tapped on their own.
- Jobs (v1.12): the policy holds ONE job_template. A person's security-key tap
  on a job card opens a JOB-... gate from it, locks the job's targets (name +
  SHA-256 each) and assigns its reviewers, so the policy file never changes for
  a new job. A card can't be edited or reused. Every job build and its final
  tap cite the card's target list. Each template base check needs a held-out
  fixture rule at install.
- Anything missing, broken or unclear = NO.

Mode on one PC: "alarm". It CATCHES changes to its book, policy, program files,
fixtures, raw logs and an outside copy of the latest fingerprint on every read.
It cannot BLOCK an agent with full access to the same PC. See README.md for the
accepted one-PC limits.

History: 28 rounds of independent adversarial review (a different AI model than
the one that wrote it), each round's findings fixed and pinned by a regression
test (135 in run_checks.py), plus 32 Human Sign-Off checks (SO-*) and 8 job card checks (JC-*).
"""
import copy, functools, glob, hashlib, hmac, io, json, math, os, secrets, threading, time, zipfile
from contextlib import contextmanager

try:
    from . import ed25519
except ImportError:
    import ed25519

GENESIS = "0" * 64
HEX64 = set("0123456789abcdef")
ACTOR_FIELDS = {"kind", "vendor", "role", "pub_hex", "responsive", "signer", "rp_id", "cred_id", "require_uv",
                "attestation", "client_data"}
KINDS = ("human", "worker", "reviewer", "runner")
MAX_TTL = 86400
GRANT_MARGIN_S = 5      # a grant-bound step must be stamped at least this long before the grant ends
GATE_FIELDS = {"title", "requires_gates", "required_roles", "required_tests", "needs_review",
               "required_approvals", "allowed_actions", "needs_art_ref"}
JOB_PREFIX = "JOB-"     # v0.40: gates named JOB-... come only from tapped job cards, never the rule file
JOB_TEMPLATE_FIELDS = GATE_FIELDS - {"title"}
JOB_MAX_TARGETS = 10000
JOB_CARD_KEYS = ("job", "title", "targets", "reviewers", "nonce", "by")
RESERVED_NAMES = {"con", "prn", "aux", "nul"} | {f"com{i}" for i in range(1, 10)} | {f"lpt{i}" for i in range(1, 10)}
ARCHIVE_MAGIC = (b"PK", b"\x1f\x8b", b"7z\xbc\xaf\x27\x1c", b"Rar!", b"\xfd7zXZ\x00", b"BZh", b"\x28\xb5\x2f\xfd", b"MSCF")


def _no_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"duplicate key {k!r}")     # two values for one setting: ambiguous
        out[k] = v
    return out


def _is_tar(data):
    """A TAR archive (a packed folder): the POSIX/GNU "ustar" mark, or an old-style header
    whose checksum is valid. Its members can hold compressed data the secret check can't read."""
    if len(data) < 512:
        return False
    if data[257:262] == b"ustar":
        return True
    try:
        import tarfile
        tarfile.TarInfo.frombuf(bytes(data[:512]), "utf-8", "surrogateescape")
        return True
    except Exception:
        return False


def _looks_archive(data):
    return data.startswith(ARCHIVE_MAGIC) or _is_tar(data)


def _norm_entry(name):
    """A package entry name as Windows would resolve it, or None if it is unsafe or has
    a Windows alias form (trailing dot/space, drive or stream colon, device name, 8.3 alias)."""
    n = name.replace("\\", "/")
    if n.startswith("/"):
        return None
    out = []
    for part in n.split("/"):
        if part in ("", "."):
            continue
        if part == ".." or ":" in part or part != part.rstrip(" .") or "~" in part:
            return None
        if part.split(".")[0].lower() in RESERVED_NAMES:
            return None
        out.append(part.lower())
    return "/".join(out) if out else None


# ---------- secret check: passwords and keys never go into the referee's keeping ----------
import re as _re
JOB_RE = _re.compile(r"JOB-[A-Za-z0-9_-]{1,48}")   # v0.40 job card names
_SECRET_PATTERNS = [
    ("an API key (sk-...)", _re.compile(rb"\bsk-(?:ant-)?[A-Za-z0-9_\-]{20,}")),
    ("a GitHub token", _re.compile(rb"\bgh[pousr]_[A-Za-z0-9]{30,}")),
    ("an AWS key", _re.compile(rb"\bAKIA[0-9A-Z]{16}\b")),
    ("a Google API key", _re.compile(rb"\bAIza[0-9A-Za-z_\-]{35}\b")),
    ("a Slack token", _re.compile(rb"\bxox[abprs]-[A-Za-z0-9\-]{10,}")),
    ("a bearer token", _re.compile(rb"\b[Bb]earer\s{1,64}[A-Za-z0-9\-._~+/]{20}")),
    ("a login token (JWT)", _re.compile(rb"\beyJ[A-Za-z0-9_\-]{10,}\.[A-Za-z0-9_\-]{10,}\.[A-Za-z0-9_\-]{10,}")),
    ("a private key", _re.compile(rb"-----BEGIN [A-Z ]*PRIVATE KEY-----")),
    ("a password or key setting", _re.compile(
        rb"(?i)\b(?:password|passwd|pwd|api[_\-]?key|secret[_\-]?key|access[_\-]?token|auth[_\-]?token|client[_\-]?secret)"
        rb"['\"]?[ \t]{0,64}[:=][ \t]{0,64}(?:\"[^\"\n]{8}|'[^'\n]{8}|[^\s'\"]{8}|\s{1,64}[^\s'\"]{8})")),
                                     # v0.27: every gap is bounded (no unlimited run of spaces), and only the
                                     # first 8 value characters are needed: a match always fits in the overlap
]
_SCAN_CHUNK = 8 << 20                  # read big files in 8 MB pieces...
_SCAN_OVERLAP = 1 << 20                # ...overlapping by 1 MB: far longer than any bounded match, so a
                                       # secret across a cut is always whole in one piece
_SCAN_ZIP_LIMIT = 4 << 30              # unpacked bytes checked inside one archive before refusing
_SCAN_ZIP_DEPTH = 3                    # archives inside archives


_OTHER_PACKED = [(b"7z\xbc\xaf\x27\x1c", "7-Zip"), (b"Rar!\x1a\x07", "RAR"), (b"\x1f\x8b", "gzip"),
                 (b"BZh", "bzip2"), (b"\xfd7zXZ\x00", "xz"), (b"\x28\xb5\x2f\xfd", "zstd"),
                 (b"MSCF", "cabinet")]


class _ScanTooBig(Exception):
    pass


def _texts(data):
    """The readable forms of these bytes: as they are, and ALWAYS as UTF-16 text too (both byte
    orders, both alignments): no guess from the opening bytes decides whether UTF-16 is checked
    (Windows tools often write UTF-16, with or without a byte-order mark)."""
    yield data
    for start in (0, 1):
        part = data[start:]
        part = part[: len(part) - (len(part) % 2)]
        if part:
            for enc in ("utf-16-le", "utf-16-be"):
                yield part.decode(enc, "replace").encode("utf-8", "replace")


_WS_RUN = _re.compile(rb"\s{2,}")
_BLANK_BYTES = [bytes([c]) for c in b" \t\n\r\x0b\x0c\x00"]   # blank in text, UTF-16 zero bytes included
_CARRY_KEEP = 4096                     # carried tail holds at least this many non-blank bytes...
_CARRY_MAX = 2 * _SCAN_CHUNK           # ...and a tail that would have to grow past this is refused


def _match_piece(piece):
    """Every readable form of the piece is matched twice: as it is (a quoted value keeps its own
    spaces) and with blank runs squeezed to one space (padding can't stretch a setting apart)."""
    for form in _texts(piece):
        for f in (form, _WS_RUN.sub(b" ", form)):
            for name, pat in _SECRET_PATTERNS:
                if pat.search(f):
                    return name
    return None


def _carry(buf):
    """The tail of a piece that goes in front of the next one: everything from the start of
    its last _CARRY_KEEP non-blank bytes. Blank runs count for nothing here, however long, so
    no padding (in any encoding) can push the start of a setting out of the next piece."""
    n, w = len(buf), 1 << 16
    while True:
        start = max(0, n - w)
        win = buf[start:]
        nonblank = len(win) - sum(win.count(b) for b in _BLANK_BYTES)
        if nonblank >= _CARRY_KEEP or start == 0:
            return win
        w *= 2


_TOO_BLANK = "a very long run of blank space (it could hide a setting across a cut)"


def _scan_bytes(data):
    """Big inputs are checked in pieces with a carried tail so memory stays bounded."""
    if len(data) <= 2 * _SCAN_CHUNK:
        return _match_piece(data)
    prev = b""
    for i in range(0, len(data), _SCAN_CHUNK):
        piece = prev + data[i:i + _SCAN_CHUNK]
        kind = _match_piece(piece)
        if kind:
            return kind
        prev = _carry(piece)
        if len(prev) > _CARRY_MAX:
            return _TOO_BLANK
    return None


def _scan_zip(data, depth, budget):
    try:
        zf = zipfile.ZipFile(io.BytesIO(data))
        infos = zf.infolist()
    except Exception:
        if data[:4] == b"PK\x03\x04":      # it IS an archive, but it can't be opened: never waved through
            return "an archive that can't be inspected"
        return None                    # not an archive after all: the raw scan stands
    for info in infos:                 # directory entries too: a "folder" can still carry data
        if info.file_size > budget[0]:
            raise _ScanTooBig()
        keep_all = info.file_size <= (64 << 20)        # small enough to test as an archive by structure
        try:
            with zf.open(info) as f:
                prev, parts, first, last, head = b"", [], True, b"", b""
                while True:
                    chunk = f.read(_SCAN_CHUNK)
                    if not chunk:
                        break
                    if first:
                        first, head = False, chunk[:4]
                        for magic, what in _OTHER_PACKED:          # a packed file it can't open, inside
                            if chunk[:len(magic)] == magic:
                                return f"a packed file ({what}) inside the archive ({info.filename})"
                        if _is_tar(chunk):                         # a packed folder inside: refused too
                            return f"a packed file (TAR) inside the archive ({info.filename})"
                    budget[0] -= len(chunk)
                    if budget[0] < 0:
                        raise _ScanTooBig()
                    piece = prev + chunk
                    kind = _match_piece(piece)
                    if kind:
                        return f"{kind} (inside {info.filename})"
                    prev = _carry(piece)
                    if len(prev) > _CARRY_MAX:
                        return f"{_TOO_BLANK} (inside {info.filename})"
                    last = (last + chunk)[-(65557 + 4):]
                    if keep_all:
                        parts.append(chunk)
        except _ScanTooBig:
            raise
        except Exception:
            return f"an archive member that can't be read ({info.filename})"
        if keep_all and parts:
            whole = b"".join(parts)
            if whole[:4] == b"PK\x03\x04" or zipfile.is_zipfile(io.BytesIO(whole)):   # by structure
                if depth >= _SCAN_ZIP_DEPTH:
                    return f"an archive nested too deep to check ({info.filename})"
                inner = _scan_zip(whole, depth + 1, budget)
                if inner:
                    return inner
        elif b"PK\x05\x06" in last or head == b"PK\x03\x04":
            return f"an inner archive too big to check ({info.filename})"
    return None


def secret_found(data):
    """What kind of secret this text or file seems to hold, or None. Checked BEFORE anything
    is kept: a log, build or note that looks like it holds a password or key is refused whole
    (never blanked out -- that would change the bytes the evidence is fingerprinted by)."""
    if isinstance(data, str):
        data = data.encode("utf-8", "replace")
    kind = _scan_bytes(data)
    if kind:
        return kind
    for magic, what in _OTHER_PACKED:
        if data[:len(magic)] == magic:
            return f"a packed file ({what}) the referee can't open and check"
    if _is_tar(data):
        return "a packed file (TAR) the referee can't open and check"
    if data[:4] == b"PK\x03\x04" or b"PK\x05\x06" in data[-65557:]:    # a ZIP archive: its unpacked contents too
        try:
            return _scan_zip(data, 1, [_SCAN_ZIP_LIMIT])
        except _ScanTooBig:
            return "more packed content than the referee can check"
    return None


def _no_secret(data, what):
    kind = secret_found(data)
    if kind:
        raise Denied(f"refused: {what} looks like it contains {kind}. Remove it and hand it over again; "
                     f"nothing was kept")


class Denied(Exception):
    """The referee said no. Carries the reason."""


def _canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


_DIR_FSYNC = os.fsync          # captured once: used only to make a folder entry durable


class _LateProblem(Exception):
    """A check that failed AFTER the FINISHED marker was written: the yes is withdrawn."""


def _publish(tmp, dst):
    """Swap a fully written side file into place AND make the new name durable: on Windows
    the move is written through to disk before it returns; elsewhere the folder is synced."""
    if os.name == "nt":
        import ctypes
        k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        k32.MoveFileExW.argtypes = (ctypes.c_wchar_p, ctypes.c_wchar_p, ctypes.c_uint32)
        k32.MoveFileExW.restype = ctypes.c_int
        if not k32.MoveFileExW(tmp, dst, 0x1 | 0x8):     # REPLACE_EXISTING | WRITE_THROUGH
            err = ctypes.get_last_error()
            raise OSError(err, f"could not publish {os.path.basename(dst)} (Windows error {err})")
        return
    os.replace(tmp, dst)
    fd = os.open(os.path.dirname(os.path.abspath(dst)) or ".", os.O_RDONLY)
    try:
        _DIR_FSYNC(fd)
    finally:
        os.close(fd)


def _verify_sync(path, expect):
    """Read, check and force to disk ONE open file: the bytes checked are the bytes synced.
    Raises OSError if it can't be opened or synced; returns False if it doesn't match."""
    with open(path, "rb+") as f:
        data = f.read()
        if sha256_hex(data) != expect:
            return False
        os.fsync(f.fileno())
    return True


def _sync_file(path):
    """Force an EXISTING kept file to disk (a retry after a failed sync must not skip it)."""
    with open(path, "rb+") as f:
        os.fsync(f.fileno())


def _write_durable(path, raw):
    """Write a kept copy and force it to disk before any record that depends on it."""
    with open(path, "wb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())


def sha256_hex(data):
    if isinstance(data, str):
        data = data.encode("utf-8")
    return hashlib.sha256(data).hexdigest()


def _is_sha(s):
    return isinstance(s, str) and len(s) == 64 and set(s) <= HEX64


def sign(secret, payload):
    """Sign a dict with a 32-byte Ed25519 private key. Used by each actor's OWN
    tool, never by the referee. The payload must include 'install'."""
    return ed25519.sign(secret, _canon(payload).encode()).hex()


def public_hex(secret):
    return ed25519.public_key(secret).hex()


# ---------- Human Sign-Off: approvals signed by a hardware security key (v0.29) ----------
# A human actor may register "signer": "webauthn". Its signature is then a FIDO2/WebAuthn
# assertion from a security key (YubiKey 5, Ed25519 / COSE alg -8), made by a TAP:
#   sig = "wa1:" + hex(authenticatorData) + ":" + hex(clientDataJSON) + ":" + hex(signature)
# The key signs authenticatorData || SHA-256(clientDataJSON); clientDataJSON's challenge is
# base64url(SHA-256(the exact record message)), so a tap only ever approves that one record.
WA_PREFIX = "wa1:"
WA_UP, WA_UV, WA_AT = 0x01, 0x04, 0x40     # flags: user present, user verified, attested data
_RP_CHARS = set("abcdefghijklmnopqrstuvwxyz0123456789.-")


def _b64url(data):
    import base64
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode("ascii")


def _hex_bytes(s, lo, hi):
    if not (isinstance(s, str) and len(s) % 2 == 0 and lo * 2 <= len(s) <= hi * 2 and set(s) <= HEX64):
        return None
    return bytes.fromhex(s)


def approver_roles(policy):
    """Every role that can approve somewhere. People in these roles must sign with a security key."""
    tpl = policy.get("job_template")                # v0.40: a role that can open or approve jobs is an approver too
    extra = tpl.get("required_approvals", []) if isinstance(tpl, dict) and isinstance(tpl.get("required_approvals"), list) else []
    return {r for g in policy.get("gates", {}).values() for r in g.get("required_approvals", [])
            if isinstance(r, str)} | {r for r in extra if isinstance(r, str)}


def actor_signer_problem(a, at=None, approvers=frozenset()):
    """None if the actor's signing settings are well formed, else the reason. `at` is the time used
    for the key's factory certificate dates; `approvers` are the roles that must use a security key."""
    wa_keys = {"rp_id", "cred_id", "require_uv", "attestation", "client_data"}
    if a.get("role") in approvers and a.get("signer") != "webauthn":
        return f"role {a.get('role')!r} approves, so it must sign with a hardware security key (signer \"webauthn\")"
    if "signer" not in a:
        return "security-key settings without \"signer\"" if wa_keys & set(a) else None
    if a["signer"] != "webauthn":
        return "unknown signer (only \"webauthn\")"
    if a.get("kind") != "human":
        return "only a person signs with a security key"
    rp = a.get("rp_id")
    if not (isinstance(rp, str) and 1 <= len(rp) <= 253 and set(rp) <= _RP_CHARS and "." in rp
            and not rp.startswith((".", "-")) and not rp.endswith((".", "-"))):
        return "security key needs a valid rp_id (lowercase name like referee.local)"
    if _hex_bytes(a.get("cred_id"), 1, 1023) is None:
        return "security key needs its credential id (lowercase hex)"
    if "require_uv" in a and type(a["require_uv"]) is not bool:
        return "require_uv must be true or false"
    return attestation_problem(a, at)


def webauthn_check(a, msg, sig):
    """Verify a security-key assertion over msg for actor a. Returns (ok, counter, why).
    Pure function of its inputs, so results are cached (every re-read checks every tap again)."""
    if not (isinstance(sig, str) and len(sig) <= WA_SIG_MAX):
        return False, None, "not a security-key signature (or too long)"
    try:
        return _webauthn_check(a["pub_hex"], a["rp_id"], bool(a.get("require_uv")), bytes(msg), sig)
    except TypeError:                     # an unhashable signature value: not a security-key signature
        return False, None, "not a security-key signature"


WA_BATCH_PREFIX = "wab1:"
WA_SIG_MAX = len(WA_PREFIX) + 2 * 1024 + 1 + 2 * 4096 + 1 + 128      # longest well-formed tap
WA_BATCH_SIG_MAX = len(WA_BATCH_PREFIX) + 2 * 65536 + 1 + WA_SIG_MAX
APPROVAL_KEYS = ("gate", "candidate_id", "decision", "nonce", "art_ref")
BATCH_MAX = 50


def batch_message(install, items):
    """The exact bytes one tap signs for a batch report: every listed approval at once.
    Each item is one approval (or rejection) record's signed fields."""
    return _canon({"kind": "approval_batch", "install": install, "items": items}).encode()


def parse_batch_sig(sig):
    """'wab1:' + hex(batch message) + ':' + the tap (as in wa1). Returns (message bytes, items, tap) or None."""
    if not (isinstance(sig, str) and len(sig) <= WA_BATCH_SIG_MAX and sig.startswith(WA_BATCH_PREFIX)):
        return None
    head, sep, tap = sig[len(WA_BATCH_PREFIX):].partition(":")
    raw = _hex_bytes(head, 2, 65536)
    if raw is None or not sep:
        return None
    try:
        doc = json.loads(raw.decode("utf-8"), object_pairs_hook=_no_dup_keys)
        if not (isinstance(doc, dict) and set(doc) == {"kind", "install", "items"} and doc["kind"] == "approval_batch"
                and isinstance(doc["items"], list) and _canon(doc).encode() == raw):
            return None
    except (ValueError, UnicodeDecodeError, RecursionError, TypeError):
        return None
    return raw, doc, WA_PREFIX + tap


@functools.lru_cache(maxsize=4096)
def _webauthn_check(pub_hex, rp_id, require_uv, msg, sig):
    a = {"pub_hex": pub_hex, "rp_id": rp_id, "require_uv": require_uv}
    if not (isinstance(sig, str) and sig.startswith(WA_PREFIX)):
        return False, None, "not a security-key signature"
    parts = sig[len(WA_PREFIX):].split(":")
    if len(parts) != 3:
        return False, None, "security-key signature is malformed"
    ad, cdj, s = _hex_bytes(parts[0], 37, 1024), _hex_bytes(parts[1], 2, 4096), _hex_bytes(parts[2], 64, 64)
    if ad is None or cdj is None or s is None:
        return False, None, "security-key signature is malformed"
    if ad[:32] != hashlib.sha256(a["rp_id"].encode("ascii")).digest():
        return False, None, "security key signed for a different relying party"
    flags = ad[32]
    if not flags & WA_UP:
        return False, None, "security key: no tap (user not present)"
    if a.get("require_uv") and not flags & WA_UV:
        return False, None, "security key: PIN not verified"
    if flags & WA_AT:
        return False, None, "security key: registration data in an approval"
    try:
        cd = json.loads(cdj.decode("utf-8"), object_pairs_hook=_no_dup_keys)
    except (ValueError, UnicodeDecodeError, RecursionError):
        return False, None, "security key: client data unreadable"
    if not isinstance(cd, dict) or cd.get("type") != "webauthn.get":
        return False, None, "security key: not an approval assertion"
    if "crossOrigin" in cd and cd["crossOrigin"] is not False:
        return False, None, "security key: cross-origin assertion"
    if cd.get("origin") != "https://" + a["rp_id"]:
        return False, None, "security key: tap came from a different origin"
    if cd.get("challenge") != _b64url(hashlib.sha256(msg).digest()):
        return False, None, "security key: tap was for a different record"
    try:
        ok = ed25519.verify(bytes.fromhex(a["pub_hex"]), ad + hashlib.sha256(cdj).digest(), s)
    except Exception:
        ok = False
    if not ok:
        return False, None, "security key: signature invalid"
    return True, int.from_bytes(ad[33:37], "big"), None


# ---------- Hardware attestation: proof that a security key is a real YubiKey ----------
# At setup the key returns a "packed" attestation: its factory certificate (made by Yubico)
# signs the new credential. The referee checks that certificate chains to a pinned Yubico root,
# and that it signed this exact credential. A key made by software has no Yubico certificate.
# Pure standard library: a strict DER reader, RSA (PKCS#1 v1.5) and ECDSA P-256 verification.
# The pinned certificates are Yubico's public CA certificates (developers.yubico.com/PKI).

ATT_MAX_HEX = 16384                       # attestation object: at most 8 KB
ATT_CDJ_MAX_HEX = 2048                    # registration client data: at most 1 KB
_OID_RSA = "1.2.840.113549.1.1.1"
_OID_EC = "1.2.840.10045.2.1"
_OID_P256 = "1.2.840.10045.3.1.7"
_OID_SIG = {"1.2.840.113549.1.1.11": ("rsa", "sha256"), "1.2.840.113549.1.1.12": ("rsa", "sha384"),
            "1.2.840.113549.1.1.13": ("rsa", "sha512"), "1.2.840.10045.4.3.2": ("ec", "sha256")}
_DIGEST_INFO = {"sha256": bytes.fromhex("3031300d060960864801650304020105000420"),
                "sha384": bytes.fromhex("3041300d060960864801650304020205000430"),
                "sha512": bytes.fromhex("3051300d060960864801650304020305000440")}
_OID_BASIC = "2.5.29.19"
_OID_KEYUSAGE = "2.5.29.15"
_OID_AAGUID = "1.3.6.1.4.1.45724.1.1.4"
_OID_OU = "2.5.4.11"
_KNOWN_CRITICAL = {_OID_BASIC, _OID_KEYUSAGE}


def _der(data, i=0):
    """One strict DER element at i -> (tag, content, end). Raises ValueError on anything loose."""
    if i + 2 > len(data):
        raise ValueError("short")
    tag = data[i]
    if tag & 0x1F == 0x1F:
        raise ValueError("long tag")
    ln = data[i + 1]; j = i + 2
    if ln & 0x80:
        k = ln & 0x7F
        if k == 0 or k > 3 or j + k > len(data) or data[j] == 0:
            raise ValueError("bad length")
        ln = int.from_bytes(data[j:j + k], "big"); j += k
        if ln < 0x80 or (k > 1 and ln < (1 << (8 * (k - 1)))):
            raise ValueError("non-minimal length")
    if j + ln > len(data):
        raise ValueError("overrun")
    return tag, data[j:j + ln], j + ln


def _der_seq(content):
    """All elements of a constructed value, which must be exactly consumed."""
    out, i = [], 0
    while i < len(content):
        t, c, e = _der(content, i)
        out.append((t, c, content[i:e])); i = e
    return out


def _der_int(c):
    if not c or (len(c) > 1 and ((c[0] == 0 and c[1] < 0x80) or (c[0] == 0xFF and c[1] >= 0x80))):
        raise ValueError("bad integer")
    if c[0] & 0x80:
        raise ValueError("negative integer")
    return int.from_bytes(c, "big")


def _der_oid(c):
    """Every sub-identifier is base-128 (the first one too, which holds the first two arcs)."""
    if not c or c[-1] & 0x80:
        raise ValueError("bad oid")
    subs, v, fresh = [], 0, True
    for b in c:
        if fresh and b == 0x80:
            raise ValueError("bad oid")                  # a sub-identifier with a leading zero digit
        v = (v << 7) | (b & 0x7F); fresh = False
        if not b & 0x80:
            subs.append(v); v = 0; fresh = True
    first = subs[0]
    a = 0 if first < 40 else 1 if first < 80 else 2
    return ".".join(str(x) for x in [a, first - 40 * a] + subs[1:])


def _der_bits(c):
    if not c or c[0] != 0:
        raise ValueError("bit string with unused bits")
    return c[1:]


def _der_flag_bits(c):
    """A DER named-bit string (key usage) -> set of bit numbers. Unused bits must be zero and
    trailing zero bits dropped, as DER requires."""
    if not c or c[0] > 7 or (len(c) == 1 and c[0] != 0):
        raise ValueError("bad bit string")
    if len(c) > 1:                        # unused bits zero, and the last used bit set (no trailing zeros)
        if c[-1] & ((1 << c[0]) - 1) or not c[-1] & (1 << c[0]):
            raise ValueError("bad bit string")
    out = set()
    for i, byte in enumerate(c[1:]):
        for j in range(8):
            if byte & (0x80 >> j):
                out.add(8 * i + j)
    return out


def _alg(content):
    items = _der_seq(content)
    if not items or items[0][0] != 0x06 or len(items) > 2:
        raise ValueError("bad algorithm")
    return _der_oid(items[0][1]), items[1] if len(items) == 2 else None


def _parse_cert(der):
    """A strict X.509 v3 certificate -> dict with the parts the attestation check needs."""
    t, c, e = _der(der)
    if t != 0x30 or e != len(der):
        raise ValueError("not one certificate")
    top = _der_seq(c)
    if len(top) != 3 or top[0][0] != 0x30 or top[1][0] != 0x30 or top[2][0] != 0x03:
        raise ValueError("bad certificate")
    tbs_raw = top[0][2]
    sig_oid, sig_param = _alg(top[1][1])
    sig = _der_bits(top[2][1])
    f = _der_seq(top[0][1])
    if not f or f[0][0] != 0xA0:
        raise ValueError("not a version 3 certificate")   # only v3 certificates are used here
    v = _der_seq(f[0][1])
    if len(v) != 1 or v[0][0] != 0x02 or _der_int(v[0][1]) != 2:
        raise ValueError("not a version 3 certificate")
    version, k = 3, 1
    if len(f) < k + 6:
        raise ValueError("short certificate")
    serial, inner_alg, issuer, validity, subject, spki = f[k:k + 6]
    if serial[0] != 0x02 or inner_alg[0] != 0x30 or issuer[0] != 0x30 or validity[0] != 0x30 \
            or subject[0] != 0x30 or spki[0] != 0x30:
        raise ValueError("bad certificate fields")
    if len(serial[1]) > 20 or _der_int(serial[1]) == 0:
        raise ValueError("bad serial number")          # positive, at most 20 bytes
    for t_, c_, _ in _der_seq(issuer[1]) + _der_seq(subject[1]):
        if t_ != 0x31 or not _der_seq(c_):
            raise ValueError("bad name")
        members = [raw_ for _t, _c, raw_ in _der_seq(c_)]
        if members != sorted(members) or len(set(members)) != len(members):
            raise ValueError("bad name")                # DER: a SET's members in order, no repeats
        for t2_, c2_, _ in _der_seq(c_):
            pr = _der_seq(c2_)
            if t2_ != 0x30 or len(pr) != 2 or pr[0][0] != 0x06:
                raise ValueError("bad name")
            _der_oid(pr[0][1])
    if _alg(inner_alg[1]) [0] != sig_oid or inner_alg[2] != top[1][2]:
        raise ValueError("signature algorithm mismatch")
    times = _der_seq(validity[1])
    if len(times) != 2:
        raise ValueError("bad validity")
    _cert_time(*times[0][:2]); _cert_time(*times[1][:2])   # both well formed
    sp = _der_seq(spki[1])
    if len(sp) != 2 or sp[0][0] != 0x30 or sp[1][0] != 0x03:
        raise ValueError("bad public key")
    key_alg, key_param = _alg(sp[0][1])
    key = _der_bits(sp[1][1])
    ext = {}
    rest = f[k + 6:]
    for t2, c2, raw2 in rest:
        if t2 != 0xA3 or ext:                          # only one extensions block (no unique ids)
            raise ValueError("unexpected certificate field")
        outer = _der_seq(c2)
        if len(outer) != 1 or outer[0][0] != 0x30 or not _der_seq(outer[0][1]):
            raise ValueError("bad extensions")
        for t3, c3, _ in _der_seq(outer[0][1]):
            parts = _der_seq(c3)
            if t3 != 0x30 or not 2 <= len(parts) <= 3 or parts[0][0] != 0x06 or parts[-1][0] != 0x04:
                raise ValueError("bad extension")
            oid = _der_oid(parts[0][1])
            crit = False
            if len(parts) == 3:
                if parts[1][0] != 0x01 or parts[1][1] not in (b"\xff",):
                    raise ValueError("bad critical flag")   # DER: FALSE is omitted, TRUE is 0xFF
                crit = True
            if oid in ext:
                raise ValueError("extension given twice")
            ext[oid] = (crit, parts[-1][1])
    return {"tbs": tbs_raw, "sig_oid": sig_oid, "sig_param": sig_param, "sig": sig, "version": version,
            "issuer": issuer[2], "subject": subject[2], "subject_content": subject[1],
            "times": times, "key_alg": key_alg, "key_param": key_param, "key": key, "ext": ext}


def _basic(cert):
    """basicConstraints -> (cA, pathLenConstraint or None); (None, None) when absent. Strict DER:
    SEQUENCE { cA BOOLEAN (TRUE only; FALSE is omitted), pathLen INTEGER (only with cA) }."""
    if _OID_BASIC not in cert["ext"]:
        return None, None
    _, val = cert["ext"][_OID_BASIC]
    t, c, e = _der(val)
    if t != 0x30 or e != len(val):
        raise ValueError("bad basicConstraints")
    items = _der_seq(c)
    ca, plen = False, None
    if items and items[0][0] == 0x01:
        if items[0][1] != b"\xff":
            raise ValueError("bad basicConstraints")      # DER: cA FALSE is omitted
        ca, items = True, items[1:]
    if items:
        if len(items) != 1 or items[0][0] != 0x02 or not ca:
            raise ValueError("bad basicConstraints")
        plen = _der_int(items[0][1])
    return ca, plen


def _basic_ca(cert):
    """True/False from basicConstraints cA (absent extension -> None)."""
    return _basic(cert)[0]


def _key_usage(cert):
    """Key-usage bits, or None when the extension is absent."""
    if _OID_KEYUSAGE not in cert["ext"]:
        return None
    _, val = cert["ext"][_OID_KEYUSAGE]
    t, c, e = _der(val)
    if t != 0x03 or e != len(val):
        raise ValueError("bad key usage")
    return _der_flag_bits(c)


_KU_DIGITAL_SIGNATURE, _KU_CERT_SIGN = 0, 5


def _ca_ok(cert):
    """A certificate may sign others: v3, cA TRUE, key usage present with certificate signing,
    and no critical extension this checker doesn't understand."""
    if cert["version"] != 3 or _basic(cert)[0] is not True:
        return False
    ku = _key_usage(cert)
    if ku is None or _KU_CERT_SIGN not in ku:
        return False
    return not any(crit and oid not in _KNOWN_CRITICAL for oid, (crit, _) in cert["ext"].items())


def _cert_time(t, c):
    """UTCTime (YYMMDDHHMMSSZ) or GeneralizedTime (YYYYMMDDHHMMSSZ) -> seconds. Only real dates:
    ASCII digits, month 1-12, a day that exists in that month, hour < 24, minute and second < 60."""
    import calendar
    s = c.decode("ascii")
    digits = s[:-1]
    if not (s.endswith("Z") and digits.isascii() and digits.isdigit()):
        raise ValueError("bad time")
    if t == 0x17 and len(s) == 13:
        y = int(s[:2]); y += 2000 if y < 50 else 1900; rest = s[2:12]
    elif t == 0x18 and len(s) == 15:
        y = int(s[:4]); rest = s[4:14]
        if 1950 <= y <= 2049:
            raise ValueError("bad time")               # RFC 5280: these years are UTCTime
    else:
        raise ValueError("bad time")
    mo, d, h, mi, se = (int(rest[i:i + 2]) for i in range(0, 10, 2))
    if not (1 <= mo <= 12 and 1 <= d <= calendar.monthrange(y, mo)[1] and h < 24 and mi < 60 and se < 60):
        raise ValueError("bad time")
    return calendar.timegm((y, mo, d, h, mi, se, 0, 0, 0))


def _rsa_verify(key_der, hname, data, sig):
    t, c, e = _der(key_der)
    if t != 0x30 or e != len(key_der):
        raise ValueError("bad RSA key")
    parts = _der_seq(c)
    if len(parts) != 2 or parts[0][0] != 0x02 or parts[1][0] != 0x02:
        raise ValueError("bad RSA key")
    n, ex = _der_int(parts[0][1]), _der_int(parts[1][1])
    k = (n.bit_length() + 7) // 8
    if n.bit_length() < 2048 or ex < 3 or ex % 2 == 0 or len(sig) != k:
        return False
    s = int.from_bytes(sig, "big")
    if s >= n:
        return False
    em = pow(s, ex, n).to_bytes(k, "big")
    t_ = _DIGEST_INFO[hname] + hashlib.new(hname, data).digest()
    if k < len(t_) + 11:
        return False
    return em == b"\x00\x01" + b"\xff" * (k - len(t_) - 3) + b"\x00" + t_


_P = 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
_A = _P - 3
_B = 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
_N = 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
_G = (0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
      0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5)


def _ec_add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    if p[0] == q[0]:
        if (p[1] + q[1]) % _P == 0:
            return None
        lam = (3 * p[0] * p[0] + _A) * pow(2 * p[1], -1, _P) % _P
    else:
        lam = (q[1] - p[1]) * pow(q[0] - p[0], -1, _P) % _P
    x = (lam * lam - p[0] - q[0]) % _P
    return x, (lam * (p[0] - x) - p[1]) % _P


def _ec_mul(k, p):
    r = None
    while k:
        if k & 1:
            r = _ec_add(r, p)
        p = _ec_add(p, p); k >>= 1
    return r


def _p256_point(raw):
    if len(raw) != 65 or raw[0] != 4:
        return None
    x, y = int.from_bytes(raw[1:33], "big"), int.from_bytes(raw[33:], "big")
    if x >= _P or y >= _P or (y * y - (x * x * x + _A * x + _B)) % _P:
        return None
    return x, y


def _ecdsa_p256_verify(point_raw, data, sig_der):
    q = _p256_point(point_raw)
    if q is None:
        return False
    try:
        t, c, e = _der(sig_der)
        if t != 0x30 or e != len(sig_der):
            return False
        rs = _der_seq(c)
        if len(rs) != 2 or rs[0][0] != 0x02 or rs[1][0] != 0x02:
            return False
        r, s = _der_int(rs[0][1]), _der_int(rs[1][1])
    except ValueError:
        return False
    if not (1 <= r < _N and 1 <= s < _N):
        return False
    z = int.from_bytes(hashlib.sha256(data).digest(), "big")
    w = pow(s, -1, _N)
    pt = _ec_add(_ec_mul(z * w % _N, _G), _ec_mul(r * w % _N, q))
    return pt is not None and pt[0] % _N == r


def _cert_signed_by(child, parent):
    """child's signature checks out with parent's public key."""
    kind, hname = _OID_SIG.get(child["sig_oid"], (None, None))
    if kind == "rsa":
        if parent["key_alg"] != _OID_RSA or (child["sig_param"] is not None and child["sig_param"][2] != b"\x05\x00"):
            return False                               # parameters: NULL, or absent (as in Yubico FIDO B2 1)
        return _rsa_verify(parent["key"], hname, child["tbs"], child["sig"])
    if kind == "ec":
        if parent["key_alg"] != _OID_EC or child["sig_param"] is not None:
            return False
        if parent["key_param"] is None or parent["key_param"][0] != 0x06 or _der_oid(parent["key_param"][1]) != _OID_P256:
            return False
        return _ecdsa_p256_verify(parent["key"], child["tbs"], child["sig"])
    return False


def _load_pinned(blobs):
    import base64
    return tuple(base64.b64decode("".join(b.split())) for b in blobs)


YUBICO_ROOTS_B64 = (
    # Yubico U2F Root CA Serial 457200631
    """MIIDHjCCAgagAwIBAgIEG0BT9zANBgkqhkiG9w0BAQsFADAuMSwwKgYDVQQDEyNZdWJpY28gVTJGIFJvb3QgQ0EgU2VyaWFs
    IDQ1NzIwMDYzMTAgFw0xNDA4MDEwMDAwMDBaGA8yMDUwMDkwNDAwMDAwMFowLjEsMCoGA1UEAxMjWXViaWNvIFUyRiBSb290
    IENBIFNlcmlhbCA0NTcyMDA2MzEwggEiMA0GCSqGSIb3DQEBAQUAA4IBDwAwggEKAoIBAQC/jwYuhBVlqaiYWEMsrWFisgJ+
    PtM91eSrpI4TK7U53mwCIawSDHy8vUmk5N2KAj9abvT9NP5SMS1hQi3usxoYGonXQgfO6ZXyUA9a+KAkqdFnBnlyugSeCOep
    8EdZFfsaRFtMjkwz5Gcz2Py4vIYvCdMHPtwaz0bVuzneueIEz6TnQjE63Rdt2zbwnebwTG5ZybeWSwbzy+BJ34ZHcUhPAY89
    yJQXuE0IzMZFcEBbPNRbWECRKgjq//qT9nmDOFVlSRCt2wiqPSzluwn+v+suQEBsUjTGMEd25tKXXTkNW21wIWbxeSyUoTXw
    LvGS6xlwQSgNpk2qXYwf8iXg7VWZAgMBAAGjQjBAMB0GA1UdDgQWBBQgIvz0bNGJhjgpToksyKpP9xv9oDAPBgNVHRMECDAG
    AQH/AgEAMA4GA1UdDwEB/wQEAwIBBjANBgkqhkiG9w0BAQsFAAOCAQEAjvjuOMDSa+JXFCLyBKsycXtBVZsJ4Ue3LbaEsPY4
    MYN/hIQ5ZM5p7EjfcnMG4CtYkNsfNHc0AhBLdq45rnT87q/6O3vUEtNMafbhU6kthX7Y+9XFN9NpmYxr+ekVY5xOxi8h9JDI
    goMP4VB1uS0aunL1IGqrNooL9mmFnL2kLVVee6/VR6C5+KSTCMCWppMuJIZII2v9o4dkoZ8Y7QRjQlLfYzd3qGtKbw7xaF1U
    sG/5xUb/Btwb2X2g4InpiB/yt/3CpQXpiWX/K4mBvUKiGn05ZsqeY1gx4g0xLBqcU9psmyPzK+Vsgw2jeRQ5JlKDyqE0hebf
    C1tvFu0CCrJFcw==""",
    # Yubico FIDO Root CA Serial 450203556
    """MIIDMzCCAhugAwIBAgIUSOEjTf//yqRfPW7Qq8qtIyCrAg8wDQYJKoZIhvcNAQELBQAwLzEtMCsGA1UEAwwkWXViaWNvIEZJ
    RE8gUm9vdCBDQSBTZXJpYWwgNDUwMjAzNTU2MCAXDTI0MDUwMTAwMDAwMFoYDzIwNjAwNDMwMDAwMDAwWjAvMS0wKwYDVQQD
    DCRZdWJpY28gRklETyBSb290IENBIFNlcmlhbCA0NTAyMDM1NTYwggEiMA0GCSqGSIb3DQEBAQUAA4IBDwAwggEKAoIBAQCd
    vl27w2gu1fPXeEFbIdqx0BalvVDVWrQPJ7HqviuEtZHlxSLxSFtcXpTolvLvof8f4tMerQTkVGzcmYzm1EBT4IJuMmoEqfkE
    EhWpsADMFrjZkqlZY9EqxQzLoVEEonE5oGxSdVCxCcLIackpyR/CCXvj1Bt/hTgE9hTlF4pRqxMkx3plF7y8dDZlRHWs7vbn
    hmBCGeI0ZPEQ6nl2mCg2r74adF2u6K9rrLfhBC3QLE8EPrgqUsI+hkuq2tK4M2SMOp8uUVVkqUeu3h0kr3WVI0W02pkgrOgi
    FKLFNkSrbYhdjMBDj5izmqfc9xJRKoDX612qd8ZGVHpT5AYFX+1hAgMBAAGjRTBDMB0GA1UdDgQWBBTZyU5DiQ/a2UEgE7qB
    K0zhIsRNRjASBgNVHRMBAf8ECDAGAQH/AgEAMA4GA1UdDwEB/wQEAwIBBjANBgkqhkiG9w0BAQsFAAOCAQEAXvnB4SLuUJfY
    MSVGAhssL/SmWli3FSccgxydvKlACcidIIWKQqa3q/QSUEQzC9DgEfMgr7iC1BkTZbILboV6UZ5knNsvjEZWuMeogJ8tgZs1
    hVvKwZizwJ+mEcmsjhIrBYuoL1T6yrOJvKFg1jv+Cy4ZwA9Bpk/V3UOir1VyK8dCtyHu6vfosotAdYx8FAuR243gRTMV6Jx8
    Jdig2JDIAQMlzVeDpSUHX/K2HXRHxHwfgjbgUjjBu/72r8OfehyhzHXI3K8CFFdflO+8nEOJK3y8F1ivgS5uN/8SmcYw/STQ
    YwhrxPuwz3nP8baMum4BB2nnYmpB60sX3bl5k8QUSw==""",
    # Yubico Attestation Root 1
    """MIIDPjCCAiagAwIBAgIUXzeiEDJEOTt14F5n0o6Zf/bBwiUwDQYJKoZIhvcNAQENBQAwJDEiMCAGA1UEAwwZWXViaWNvIEF0
    dGVzdGF0aW9uIFJvb3QgMTAgFw0yNDEyMDEwMDAwMDBaGA85OTk5MTIzMTIzNTk1OVowJDEiMCAGA1UEAwwZWXViaWNvIEF0
    dGVzdGF0aW9uIFJvb3QgMTCCASIwDQYJKoZIhvcNAQEBBQADggEPADCCAQoCggEBAMZ6/TxM8rIT+EaoPvG81ontMOo/2mQ2
    RBwJHS0QZcxVaNXvl12LUhBZ5LmiBScIZd1Rnx1od585h+/dhK7hEm7JAALkKKts1fO53KGNLZujz5h3wGncr4hyKF0G74b/
    U3K9hE5mGND6zqYchCRAHfrYMYRDF4YL0X4D5nGdxvppAy6nkEmtWmMnwO3i0TAucsrbE485HvGM4r0VpgVdJpvgQjiTJCTI
    q+D35hwtT8QDIv+nGvpcyi5wcIfCkzyCimJukhYy6KoqNMKQEdpNiSOvWyDMTMt1bwCvEzpw91u+msUt4rj0efnO9s0ZOwdw
    MRDnH4xgUl5ZLwrrPkfC1/0CAwEAAaNmMGQwHQYDVR0OBBYEFNLu71oijTptXCOXPfKF1SbxJXuSMB8GA1UdIwQYMBaAFNLu
    71oijTptXCOXPfKF1SbxJXuSMBIGA1UdEwEB/wQIMAYBAf8CAQMwDgYDVR0PAQH/BAQDAgGGMA0GCSqGSIb3DQEBDQUAA4IB
    AQC3IW/sgB9pZ8apJNjxuGoX+FkILks0wMNrdXL/coUvsrhzsvl6mePMrbGJByJ1XnquB5sgcRENFxdQFma3mio8Upf1owM1
    ZreXrJ0mADG2BplqbJnxiyYa+R11reIFTWeIhMNcZKsDZrFAyPuFjCWSQvJmNWe9mFRYFgNhXJKkXIb5H1XgEDlwiedYRM7V
    olBNlld6pRFKlX8ust6OTMOeADl2xNF0m1LThSdeuXvDyC1g9+ILfz3S6OIYgc3iroRcFD354g7rKfu67qFAw9gC4yi0xBTP
    rY95rh4/HqaUYCA/L8ldRk6H7Xk35D+WVpmq2Sh/xT5HiFuhf4wJb0bK""",
)
YUBICO_INTERMEDIATES_B64 = (
    # Yubico Attestation Intermediate A 1
    """MIIDSDCCAjCgAwIBAgIUUcmMXzRIFOgGTK0Tb3gEuZYZkBIwDQYJKoZIhvcNAQELBQAwJDEiMCAGA1UEAwwZWXViaWNvIEF0
    dGVzdGF0aW9uIFJvb3QgMTAgFw0yNDEyMDEwMDAwMDBaGA85OTk5MTIzMTIzNTk1OVowLjEsMCoGA1UEAwwjWXViaWNvIEF0
    dGVzdGF0aW9uIEludGVybWVkaWF0ZSBBIDEwggEiMA0GCSqGSIb3DQEBAQUAA4IBDwAwggEKAoIBAQDm555bWY9WW+tOY0rI
    WHldh+aNanoCZCFh7Gk3YZrQmPUw0hkSG6qYHQtP+fZyS33VErvg+BQqnmumgNhfxFrkwEZELeidBcC8C4Ag4nqqiPWpzsvI
    17NcxYlInLNLFcZY/+gOiN6ZOTihO5/vBZMbj9riaAcqliYmNGJPgTcMGaEAyMzEMNy2nm6Ep+pjP5aF6gi21t/UQFsuJ1j2
    Rj/ynM/SdRt+ecal5OYotxHkFbL9vvv2A2Ov5ITZClw4bOS9npypQimOZ5QAYytmYaQpWl/pMYz6zSj8RqkVDNEJGqNfTKA2
    ivLYwX6lSttMPapg0J84l9X0voVN/FpS4VCVAgMBAAGjZjBkMB0GA1UdDgQWBBQgKFAhG6RaW+hTy52dxeT8bC96HzAfBgNV
    HSMEGDAWgBTS7u9aIo06bVwjlz3yhdUm8SV7kjASBgNVHRMBAf8ECDAGAQH/AgECMA4GA1UdDwEB/wQEAwIBhjANBgkqhkiG
    9w0BAQsFAAOCAQEAYMzgLrJLIr0OovQnAZrRIGuabiHSUKSmbLRWpRkWeAtsChDEHpXcJ/bgDNKYWoHqQ8xRUjB4CyepYevc
    3YlrG8o7zHxpfVcaoL5SeuJkzHxKn4bTaSp9+Mvwamnp64kZMiNbFLknfP9kYKoRHkMWheRJ1UsP1z4ScmkCeILfsMs6vqov
    qjWClFsJpBcsluYHWF7bBJ1n4Rwg+ATEopY4IgGv6Zvwc+A9r+AT2hqpoSkYoAl+ANYwgslOf9sJe0V+TA9YY/UlaBmPPTd0
    //r9wvcePWZkPjKoAC/zUNhfDbh4LV8GHs3lyX2XomL/LNc8JYzyIaDEhGQveoPhh/tr1g==""",
    # Yubico Attestation Intermediate B 1
    """MIIDSDCCAjCgAwIBAgIUDqERw+4RnGSggxgUewJFEPDRZ3YwDQYJKoZIhvcNAQELBQAwJDEiMCAGA1UEAwwZWXViaWNvIEF0
    dGVzdGF0aW9uIFJvb3QgMTAgFw0yNDEyMDEwMDAwMDBaGA85OTk5MTIzMTIzNTk1OVowLjEsMCoGA1UEAwwjWXViaWNvIEF0
    dGVzdGF0aW9uIEludGVybWVkaWF0ZSBCIDEwggEiMA0GCSqGSIb3DQEBAQUAA4IBDwAwggEKAoIBAQDI7XnH+ZvDwMCQU8M8
    ZeV5qscublvVYaaRt3Ybaxn9godLx5swH0lXrdgjh5h7FpVgCgYYX7E4bl1vbzULemrMWT8N3WMGUe8QAJbBeioV7W/E+hTZ
    P/0SKJVa3ewKBo6ULeMnfQZDrVORAk8wTLq2v5Llj5vMj7JtOotKa9J7nHS8kLmzXXSaj0SwEPh5OAZUTNV4zs1bvoTAQQWr
    L4/J9QuKt6WCFE5nUNiRQcEbVF8mlqK2bx2z6okVltyDVLCxYbpUTELvY1usR3DTGPUoIClOm4crpwnDRLVHvjYePGBB//pE
    yzxA/gcScxjwaH1ZUw9bnSbHyurKqbTa1KvjAgMBAAGjZjBkMB0GA1UdDgQWBBTqt0KQngx7ZHrbVHwDunxOn9ihYTAfBgNV
    HSMEGDAWgBTS7u9aIo06bVwjlz3yhdUm8SV7kjASBgNVHRMBAf8ECDAGAQH/AgECMA4GA1UdDwEB/wQEAwIBhjANBgkqhkiG
    9w0BAQsFAAOCAQEAqQaCWMxTGqVVX7Sk7kkJmUueTSYKuU6+KBBSgwIRnlw9K7He1IpxZ0hdwpPNikKjmcyFgFPzhImwHJgx
    xuT90Pw3vYOdcJJNktDg35PXOfzSn15cFAx1RO0mPTmIb8dXiEWOpzoXvdwXDM41ZaCDYMT7w4IQtMyvE7xUBZq2bjtAnq/N
    DUA7be4H8H3ipC+/+NKlUrcUh+j48K67WI0u1m6FeQueBA7n06j825rqDqsaLs9Tb7KAHAw8PmrWaNPG2kjKerxPEfecivlF
    awp2RWZvxrVtn3TV2SBxyCJCkXsND05dCErVHSJIs+BdtTVNY9AwtyPmnyb0v4mSTzvWdw==""",
    # Yubico FIDO Attestation A 1
    """MIIDSjCCAjKgAwIBAgIUTnbbGIR2NHvzqIKFAeQwG1XBis0wDQYJKoZIhvcNAQELBQAwLjEsMCoGA1UEAwwjWXViaWNvIEF0
    dGVzdGF0aW9uIEludGVybWVkaWF0ZSBBIDEwIBcNMjQxMjAxMDAwMDAwWhgPOTk5OTEyMzEyMzU5NTlaMCYxJDAiBgNVBAMM
    G1l1YmljbyBGSURPIEF0dGVzdGF0aW9uIEEgMTCCASIwDQYJKoZIhvcNAQEBBQADggEPADCCAQoCggEBAOsXj3k04Ban4TYd
    tZKqD/OPJxyDyaPmCBUFUiaZIgTteZnj3X25DhgpZZXsC4D0ydIcrlA6wNUInORL/L9zBbTEIMAVMGo6g7UKAmb2MF6AHbnh
    YJd9eikupVNWShHNYNc4GBdO1YN6AfUqvJhHbe3V4SNMPmBREKJPVz7ThwgmggTe8Ws2K0/wsqv2wSE7pbCBsUZhIX51bZM3
    pqDwJPTmRFEvt0/6tG5eO8F3j14OXqfEhmjn1VvxKDYQOLZAxCwwgC0P4CdfWv3y8PSR8I354hO1Y+GzNjvIqX38NKLywuIY
    HFerOxNlxEMBvFhYBuRuYAkkgUaPqN6UBhsILrsCAwEAAaNmMGQwHQYDVR0OBBYEFCCoRHhiyNnbnXRWIL6ZBXoBX9YTMB8G
    A1UdIwQYMBaAFCAoUCEbpFpb6FPLnZ3F5PxsL3ofMBIGA1UdEwEB/wQIMAYBAf8CAQAwDgYDVR0PAQH/BAQDAgGGMA0GCSqG
    SIb3DQEBCwUAA4IBAQCQFafJI1/5Wg9CEEimE1RP54RgQwTNTOOQsLACTe+rItlFQzC9ZDhrV828yX7jzy+AAsp3izK7T1th
    2dl7m+tu0sw2Pa/olc02nt6PyIw348gaHzhI1+0KE45qxvFDeL2lMxbPfCYvyEEaYzjiQELU5951pXGWyKMa/4fLtO+ZKOXh
    MuVeq4rXDPI54W6JHOiAaiKdiw+5e3c2kt/jFIQtM6vMXg9LNFzdjETNt20VX9QevRpFZfucMG9wCaQDoFlPzpTMJKhPev/i
    mJmZYhKfr0lLcemtqjIxLAoqZdOYfHBg6+vAcdPI/iauGpUAv7X+UKNmDwjZ2BaH4sLwhB2m""",
    # Yubico FIDO Attestation B 1
    """MIIDSjCCAjKgAwIBAgIUR38mq26Sf2szVV2BdG6WEN7kuWUwDQYJKoZIhvcNAQELBQAwLjEsMCoGA1UEAwwjWXViaWNvIEF0
    dGVzdGF0aW9uIEludGVybWVkaWF0ZSBCIDEwIBcNMjQxMjAxMDAwMDAwWhgPOTk5OTEyMzEyMzU5NTlaMCYxJDAiBgNVBAMM
    G1l1YmljbyBGSURPIEF0dGVzdGF0aW9uIEIgMTCCASIwDQYJKoZIhvcNAQEBBQADggEPADCCAQoCggEBANY0Wb9oPoRoKoQy
    WPaJpz11vrWTg6zTtmNj2VoKRnyvKGRqpzb83w5l6YA96UYkYBDQP0ilO2DPe6wWqVR5zDfRzdcH8bh+L7dGGvae6hRTZhkF
    kCpXDs4HccknrDf8FClJ7He39Jf42/G1Qm2zz9WWmrPXtgiK/x05GjsQfGuDG1zf5QTUUie8lwymK3TfdOvNeeJAAPe2pn7I
    tfRb+rVrNWiDzlRn2vNnZ2wPo4wH/WJ6dhXZG+rMWT+a6Bocg1UfIw6kdunG4bTpZzsvacFYyR0mpf+DeOnpSWAmywJWHvTl
    f2YXxFyeXcTACdQlcMNGJ2VhZQ48xtP5/RBP/8kCAwEAAaNmMGQwHQYDVR0OBBYEFChy42okiqcTS1iqa/HRWjkBn4H/MB8G
    A1UdIwQYMBaAFOq3QpCeDHtkettUfAO6fE6f2KFhMBIGA1UdEwEB/wQIMAYBAf8CAQAwDgYDVR0PAQH/BAQDAgGGMA0GCSqG
    SIb3DQEBCwUAA4IBAQAn+RHIPbtMEDNdT1g8H/RitAkUdLgAt1tWGWnlj9knbv4/4GlX7C9p45efPO9/aZL6OV1XRKBi6Kmt
    BW5K7nuYEnMx/5BqBSbLT7rhduC49TBeMb9PHdXsTlSVNYefr1dGidr4j0xVBQLb1rknDAbdWDzKfvnayKO8Frwe7Hx843MG
    /rJ+c0XruUvbfVTCHLiIWhM7oNDhL8xob6xUo9KLKcSL+ItYsO3/9Wb8Q9GjsqL4FXsDcG1SaYh7KpfuMmOixqzJZO2nIicP
    YRg1I2SuiUfYO70tmdHcbl+kSQmSYt7rq4viILg2Gx3j9rITuWTjbaUaSSQxgOmMSHuyzMAC""",
    # Yubico FIDO Attestation B2 1
    """MIIDRzCCAjGgAwIBAgIUex9nT9vwZNXS483LdiYGfw2SjSowCwYJKoZIhvcNAQELMC4xLDAqBgNVBAMMI1l1YmljbyBBdHRl
    c3RhdGlvbiBJbnRlcm1lZGlhdGUgQiAxMCAXDTI1MDgwMTAwMDAwMFoYDzk5OTkxMjMxMjM1OTU5WjAnMSUwIwYDVQQDDBxZ
    dWJpY28gRklETyBBdHRlc3RhdGlvbiBCMiAxMIIBIjANBgkqhkiG9w0BAQEFAAOCAQ8AMIIBCgKCAQEAu1Mevny9dyO9ZUC3
    9SoMhLcR/DXrtF/ciM12tciy2EXAZ6MkrivVtCfEVM9X6ISTEnBP6uSYYov6ppv6O6Jh2NHmYm4w+JnS4VnCPU7mHAMfVI2M
    GTTMVOew0xUsG7sISIkIDUBmuk8YK9c5zic9+vFQGLIksdXO5iVFIgNG53cGXD4ZLZoAPiu0PEozxAqYIaI4gxKhOA3S8/W8
    mIWsu6ofyj4GvkFG6Z7kyF3107P7mwFHLrI3ENaPWMOFcTaGa0dw+/vVRwjRcEZBVsuuT/87ckSs0a5pkt3vZBlaYeT8pzSr
    eV7mowcIM90L2iaATlP0nxmaE6nOyTbojFVl2wIDAQABo2YwZDAdBgNVHQ4EFgQUSXEh3sa3btDurm4MM/C7S1lRuuYwHwYD
    VR0jBBgwFoAU6rdCkJ4Me2R621R8A7p8Tp/YoWEwEgYDVR0TAQH/BAgwBgEB/wIBADAOBgNVHQ8BAf8EBAMCAYYwCwYJKoZI
    hvcNAQELA4IBAQB5Gc3haftp7hKsEZso+i/Z5nRuqdmzG2WClUoRUqbaPyglnJDjKR/kfgOl6ibbF/zthm3KmXQ7HcDIP2xM
    dG7U2L2imbJQHqPf/h2Hqojb4rZgue+6W4ktSR5elR9L1rYqE/SGYM4iEKoVQSv7RT1rxIeWiKsw/Vxxi/QOnsx3F7x80CCY
    gB4E3yQx8VTW440hTEwTA1eMHOix32tPtyyHIa8PVVIfVpHQJBaMVvv508UEjwkbU2rnjfzoSTNS9A5jUQ8mBSve95rjB0do
    98EU+DxdBqX2+H6i5wlICFgzhdzcsne9hGKT6lzTX4cIdJsrY2+xleK0FFQy6lGEVLEe""",
)


ATTEST_ROOTS = _load_pinned(YUBICO_ROOTS_B64)
ATTEST_INTERMEDIATES = _load_pinned(YUBICO_INTERMEDIATES_B64)


CHAIN_MAX_INTERMEDIATES = 2              # leaf, at most two intermediates, root: four certificates


def _chain_ok(leaf, extra, roots, pool, at):
    """Leaf -> (supplied or pinned intermediates) -> a pinned root. Every link is signed by the next;
    every signer is a CA allowed to sign certificates (cA, key usage, no unknown critical extension)
    whose path-length limit covers the CA certificates below it; every certificate is valid at time
    `at` (or no date check when at is None). At most CHAIN_MAX_INTERMEDIATES intermediates."""
    root_certs = [_parse_cert(r) for r in roots]
    inter = [_parse_cert(x) for x in extra] + [_parse_cert(x) for x in pool]

    def valid(cert):
        if at is None:
            return True
        (t1, c1, _), (t2, c2, _) = cert["times"]
        return _cert_time(t1, c1) <= at <= _cert_time(t2, c2)

    def may_sign(ca, below):
        """ca can be the issuer when `below` CA certificates sit between it and the leaf."""
        if not _ca_ok(ca):
            return False
        plen = _basic(ca)[1]
        return plen is None or below <= plen

    def climb(cert, below):
        # below = CA certificates already in the path under cert's issuer (the leaf is not one)
        if below > CHAIN_MAX_INTERMEDIATES or not valid(cert):
            return False
        for r in root_certs:
            if r["subject"] == cert["issuer"] and valid(r) and may_sign(r, below) and _cert_signed_by(cert, r):
                return True
        if below == CHAIN_MAX_INTERMEDIATES:
            return False
        for c in inter:
            if c is not cert and c["subject"] == cert["issuer"] and may_sign(c, below) \
                    and _cert_signed_by(cert, c) and climb(c, below + 1):
                return True
        return False
    return climb(leaf, 0)


def _subject_has_ou(cert, value):
    for t, c, _ in _der_seq(cert["subject_content"]):         # RDN sets
        for t2, c2, _ in _der_seq(c):
            parts = _der_seq(c2)
            if len(parts) == 2 and parts[0][0] == 0x06 and _der_oid(parts[0][1]) == _OID_OU:
                try:
                    if parts[1][1].decode("utf-8") == value:
                        return True
                except UnicodeDecodeError:
                    pass
    return False


_OID_C, _OID_O, _OID_CN = "2.5.4.6", "2.5.4.10", "2.5.4.3"
_PRINTABLE = set(b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789 '()+,-./:=?")   # X.680 PrintableString


def _packed_subject_ok(cert):
    """WebAuthn packed attestation leaf subject: exactly one each of C (two-letter PrintableString),
    O, OU = "Authenticator Attestation" (UTF8String) and CN; nothing else."""
    seen = {}
    for t, c, _ in _der_seq(cert["subject_content"]):
        for t2, c2, _ in _der_seq(c):
            parts = _der_seq(c2)
            if len(parts) != 2 or parts[0][0] != 0x06:
                return False
            oid = _der_oid(parts[0][1])
            if oid in seen or oid not in (_OID_C, _OID_O, _OID_OU, _OID_CN):
                return False
            seen[oid] = (parts[1][0], parts[1][1])
    if set(seen) != {_OID_C, _OID_O, _OID_OU, _OID_CN}:
        return False
    ct, cv = seen[_OID_C]
    if ct != 0x13 or len(cv) != 2 or not cv.isalpha() or not cv.isupper():
        return False
    if seen[_OID_OU] != (0x0C, b"Authenticator Attestation"):
        return False
    for oid in (_OID_O, _OID_CN):
        tg, v = seen[oid]
        if tg not in (0x0C, 0x13) or not v:
            return False
        if tg == 0x13 and not set(v) <= _PRINTABLE:
            return False
        try:
            v.decode("utf-8")
        except UnicodeDecodeError:
            return False
    return True


def _cbor_strict(data, i=0, depth=0):
    """Definite-length CBOR (the parts WebAuthn uses) -> (value, end). Raises ValueError."""
    if depth > 8 or i >= len(data):
        raise ValueError("bad cbor")
    ib = data[i]; major, info = ib >> 5, ib & 31; i += 1
    if info < 24:
        val = info
    elif info in (24, 25, 26, 27):
        n = 1 << (info - 24)
        if i + n > len(data):
            raise ValueError("bad cbor")
        val = int.from_bytes(data[i:i + n], "big"); i += n
        if val < (24 if n == 1 else 1 << (8 * n // 2)):
            raise ValueError("non-minimal cbor")
    else:
        raise ValueError("unsupported cbor")
    if major == 0:
        return val, i
    if major == 1:
        return -1 - val, i
    if major in (2, 3):
        if i + val > len(data):
            raise ValueError("bad cbor")
        v = data[i:i + val]
        return (v if major == 2 else v.decode("utf-8")), i + val
    if major == 4:
        out = []
        for _ in range(val):
            x, i = _cbor_strict(data, i, depth + 1); out.append(x)
        return out, i
    if major == 5:
        out = {}
        for _ in range(val):
            k, i = _cbor_strict(data, i, depth + 1)
            if not isinstance(k, (int, str)) or k in out:
                raise ValueError("bad cbor map")
            v, i = _cbor_strict(data, i, depth + 1); out[k] = v
        return out, i
    raise ValueError("unsupported cbor")


@functools.lru_cache(maxsize=64)
def _attestation_problem(att_hex, cdj_hex, rp_id, cred_hex, pub_hex, at):
    att, cdj = _hex_bytes(att_hex, 64, ATT_MAX_HEX // 2), _hex_bytes(cdj_hex, 2, ATT_CDJ_MAX_HEX // 2)
    if att is None or cdj is None:
        return "security key needs its factory attestation (hex) and registration client data (hex)"
    try:
        obj, end = _cbor_strict(att)
        if end != len(att) or not isinstance(obj, dict) or set(obj) != {"fmt", "attStmt", "authData"}:
            return "attestation object is malformed"
        if obj["fmt"] != "packed":
            return "attestation is not the key's factory (packed) attestation"
        st, ad = obj["attStmt"], obj["authData"]
        if not (isinstance(st, dict) and set(st) == {"alg", "sig", "x5c"} and st["alg"] == -7
                and isinstance(st["sig"], bytes) and isinstance(st["x5c"], list) and 1 <= len(st["x5c"]) <= 4
                and all(isinstance(x, bytes) for x in st["x5c"]) and isinstance(ad, bytes)):
            return "attestation statement is not a factory certificate chain"
        if len(ad) < 55 or ad[:32] != hashlib.sha256(rp_id.encode("ascii")).digest():
            return "attestation was made for a different relying party"
        flags = ad[32]
        if not flags & WA_UP or not flags & WA_AT:
            return "attestation lacks a touch or the new credential"
        aaguid = ad[37:53]
        n = int.from_bytes(ad[53:55], "big")
        if 55 + n > len(ad) or ad[55:55 + n].hex() != cred_hex:
            return "attestation is for a different credential"
        cose, j = _cbor_strict(ad, 55 + n)
        if not (isinstance(cose, dict) and set(cose) == {1, 3, -1, -2} and cose[1] == 1 and cose[3] == -8
                and cose[-1] == 6 and isinstance(cose[-2], bytes) and cose[-2].hex() == pub_hex):
            return "attestation is for a different key"
        if flags & 0x80:                                 # extension data follows
            ext, j = _cbor_strict(ad, j)
            if not isinstance(ext, dict):
                return "attestation extensions are malformed"
        if j != len(ad):
            return "attestation has trailing data"
        try:
            cd = json.loads(cdj.decode("utf-8"), object_pairs_hook=_no_dup_keys)
        except RecursionError:
            return "registration client data is wrong"
        if not (isinstance(cd, dict) and cd.get("type") == "webauthn.create"
                and cd.get("origin") == "https://" + rp_id and isinstance(cd.get("challenge"), str)
                and cd.get("crossOrigin", False) is False):
            return "registration client data is wrong"
        leaf = _parse_cert(st["x5c"][0])
        if leaf["version"] != 3 or leaf["key_alg"] != _OID_EC or leaf["key_param"] is None \
                or leaf["key_param"][0] != 0x06 or _der_oid(leaf["key_param"][1]) != _OID_P256:
            return "factory certificate is not a P-256 attestation certificate"
        if _basic_ca(leaf) is not False or not _packed_subject_ok(leaf):
            return "factory certificate is not an authenticator attestation certificate"
        if any(crit and oid not in _KNOWN_CRITICAL for oid, (crit, _) in leaf["ext"].items()):
            return "factory certificate has an unknown critical extension"
        ku = _key_usage(leaf)
        if ku is not None and _KU_DIGITAL_SIGNATURE not in ku:
            return "factory certificate is not allowed to sign"
        if _OID_AAGUID in leaf["ext"]:
            crit, val = leaf["ext"][_OID_AAGUID]
            t, c, e = _der(val)
            if crit or t != 0x04 or e != len(val) or c != aaguid:
                return "factory certificate is for a different model (AAGUID)"
        if aaguid == bytes(16):
            return "attestation has no model id (AAGUID)"
        if not _ecdsa_p256_verify(leaf["key"], ad + hashlib.sha256(cdj).digest(), st["sig"]):
            return "factory signature over the new credential is invalid"
        if not _chain_ok(leaf, st["x5c"][1:], ATTEST_ROOTS, ATTEST_INTERMEDIATES, at):
            return "factory certificate does not chain to a pinned Yubico root"
    except (ValueError, KeyError, IndexError, TypeError, UnicodeDecodeError):
        return "attestation is malformed"
    return None


def attestation_problem(a, at=None):
    """None if actor a carries a valid Yubico factory attestation for its own credential and key.
    `at` (seconds) checks the certificates' dates; re-reads pass None (setup already checked them)."""
    att, cdj = a.get("attestation"), a.get("client_data")
    if not (isinstance(att, str) and len(att) <= ATT_MAX_HEX and isinstance(cdj, str) and len(cdj) <= ATT_CDJ_MAX_HEX):
        return "security key needs its factory attestation (hex) and registration client data (hex)"
    try:
        return _attestation_problem(a.get("attestation"), a.get("client_data"), a["rp_id"], a["cred_id"],
                                    a.get("pub_hex"), at)
    except TypeError:
        return "attestation is malformed"


LOG_KEYS = ("test", "artifact", "outcome", "fixture", "runner", "probe", "env")


def parse_log(raw):
    """A raw runner log: plain text, exact 'key=value' lines. Returns a dict, or None
    if it isn't text or is ambiguous (any key given twice, or a required key missing)."""
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        return None
    out = {}
    for line in text.replace("\r\n", "\n").split("\n"):
        if "=" in line:
            k, v = line.split("=", 1)
            k = k.strip()
            if k in out:
                return None                      # two values for one field: ambiguous, not evidence
            out[k] = v.strip()
    if any(k not in out for k in LOG_KEYS):
        return None
    return out


def _lock_fd(fd):
    if os.name == "nt":
        import msvcrt
        os.lseek(fd, 0, 0)
        msvcrt.locking(fd, msvcrt.LK_NBLCK, 1)
    else:
        import fcntl
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)


def _unlock_fd(fd):
    if os.name == "nt":
        import msvcrt
        os.lseek(fd, 0, 0)
        msvcrt.locking(fd, msvcrt.LK_UNLCK, 1)
    else:
        import fcntl
        fcntl.flock(fd, fcntl.LOCK_UN)


class Referee:
    LOCK_WAIT_S = 10.0

    def __init__(self, root, policy_path, now=time.time, anchor_path=None, watch_files=None,
                 runner_file=None, fixture_files=None):
        self.root = root
        self.policy_path = policy_path
        self.now = now
        self.anchor_path = anchor_path
        here = os.path.dirname(os.path.abspath(__file__))
        if watch_files is None:          # the referee's own program files
            watch_files = [os.path.join(here, n) for n in ("referee.py", "ed25519.py")]
        if runner_file is None:          # the test runner's program
            runner_file = os.path.join(here, "run_checks.py")
        if fixture_files is None:        # held-out fixtures: every file in fixtures/ next to the referee
            fdir = os.path.join(here, "fixtures")
            fixture_files = sorted(os.path.join(fdir, n) for n in os.listdir(fdir)) if os.path.isdir(fdir) else []
        self.runner_file = os.path.abspath(runner_file)
        self.fixture_files = [os.path.abspath(f) for f in fixture_files]
        self.watch_files = []
        for f in list(watch_files) + [self.runner_file] + self.fixture_files:
            if os.path.abspath(f) not in self.watch_files:
                self.watch_files.append(os.path.abspath(f))
        self.ledger_path = os.path.join(root, "ledger.jsonl")
        self.key_path = os.path.join(root, "keys", "referee.key")
        self.store = os.path.join(root, "store")
        self.evidence_store = os.path.join(self.store, "evidence")
        self.record_store = os.path.join(self.store, "records")
        self.anchor_store = os.path.join(self.store, "anchors")
        self.art_store = os.path.join(self.store, "art")
        self.lock_path = os.path.join(root, "ledger.lock")
        self._tlock = threading.RLock()
        self._local = threading.local()
        self._test_hook_before_commit = None     # used only by the simulator
        self._test_hook_after_recheck = None     # used only by the simulator
        self._test_hook_after_write = None       # used only by the simulator
        self._test_hook_after_grant_write = None # used only by the simulator
        self._test_hook_after_yes = None         # used only by the simulator
        self._test_hook_fsync = None             # used only by the simulator
        self._test_hook_after_marker = None      # used only by the simulator
        self._last_write_clean = True

    # ---------- one-at-a-time lock: thread lock + OS file lock ----------
    @contextmanager
    def _locked(self):
        with self._tlock:
            depth = getattr(self._local, "depth", 0)
            if depth:
                self._local.depth = depth + 1
                try:
                    yield
                finally:
                    self._local.depth -= 1
                return
            os.makedirs(self.root, exist_ok=True)
            try:
                fd = os.open(self.lock_path, os.O_CREAT | os.O_RDWR)
            except OSError as e:
                raise Denied(f"fail closed: cannot open the lock ({type(e).__name__})")
            try:
                deadline = time.monotonic() + self.LOCK_WAIT_S
                while True:
                    try:
                        _lock_fd(fd)
                        break
                    except OSError:
                        if time.monotonic() > deadline:
                            raise Denied("fail closed: record book is locked by another call (busy or stuck)")
                        time.sleep(0.02)
                self._local.depth = 1
                try:
                    yield
                finally:
                    self._local.depth = 0
                    try:
                        _unlock_fd(fd)
                    except OSError:
                        pass
            finally:
                os.close(fd)

    # ---------- setup (done once, by the owner) ----------
    def setup(self, actors, mode="alarm"):
        """actors: {id: {"kind", "vendor", "role", "pub_hex"}} -- PUBLIC keys only."""
        if mode != "alarm":
            raise Denied("setup refused: only 'alarm' mode is possible on this PC")
        if not isinstance(actors, dict) or not actors:
            raise Denied("setup refused: no actors")
        raw, pol = self._policy_read()
        if not self._policy_ok(pol):
            raise Denied("setup refused: policy malformed")
        t0 = self.now()                     # ONE clock reading: the key check and the Genesis stamp
        now = int(t0)
        clean = {}
        for aid, a in actors.items():
            if not isinstance(a, dict):
                raise Denied(f"setup refused: {aid} is not a record")
            extra = set(a) - ACTOR_FIELDS
            if extra:
                raise Denied(f"setup refused: {aid} has fields the book doesn't take ({sorted(extra)}); public keys only")
            pk = a.get("pub_hex", "")
            if not _is_sha(pk):
                raise Denied(f"setup refused: {aid} has no valid public key")
            if not ed25519.public_key_ok(bytes.fromhex(pk)):
                raise Denied(f"setup refused: {aid}'s public key is unsafe (low-order, a hidden low-order part, or not on the curve)")
            if a.get("kind") not in KINDS:
                raise Denied(f"setup refused: {aid} has an unknown kind")
            if not isinstance(a.get("vendor"), str) or not isinstance(a.get("role"), str):
                raise Denied(f"setup refused: {aid} needs a vendor and a role")
            why = actor_signer_problem(a, at=now, approvers=approver_roles(pol))
            if why:
                raise Denied(f"setup refused: {aid}: {why}")
            clean[aid] = {k: a[k] for k in ACTOR_FIELDS if k in a}
        keys = [a["pub_hex"] for a in clean.values()]
        if len(set(keys)) != len(keys):
            raise Denied("setup refused: one signing key is registered for more than one actor (they would not be independent)")
        os.makedirs(self.root, exist_ok=True)
        with self._locked():
            if os.path.exists(self.ledger_path):
                raise Denied("setup refused: a ledger already exists")
            os.makedirs(os.path.join(self.root, "keys"), exist_ok=True)
            os.makedirs(self.evidence_store, exist_ok=True)
            os.makedirs(self.record_store, exist_ok=True)
            with open(self.key_path, "wb") as f:
                f.write(secrets.token_bytes(32))
                f.flush()
                os.fsync(f.fileno())
            core = {"seq": 0, "ts": t0, "type": "GENESIS",
                    "body": {"policy_sha256": sha256_hex(raw), "mode": mode, "actors": clean,
                             "install_salt": secrets.token_hex(32)}, "prev": GENESIS}
            if self._secret_in(core["body"]):
                raise Denied("setup refused: the start record looks like it contains a password or key")
            with open(self.ledger_path, "w", encoding="utf-8", newline="\n") as f:
                f.write(_canon(self._stamp(core)) + "\n")
                f.flush()
                os.fsync(f.fileno())
            for d in (self.root, os.path.join(self.root, "keys")):
                if os.name != "nt":               # make the new names durable too (Windows: NTFS
                    fd = os.open(d, os.O_RDONLY)  # journals them; the files themselves are synced)
                    try:
                        _DIR_FSYNC(fd)
                    finally:
                        os.close(fd)

    # ---------- the record book ----------
    def _key(self):
        try:
            k = open(self.key_path, "rb").read()
        except OSError:
            raise Denied("fail closed: referee key unavailable")
        if len(k) != 32:
            raise Denied("fail closed: referee key damaged")
        return k

    def _stamp(self, core):
        h = sha256_hex(_canon(core))
        return dict(core, hash=h, sig=hmac.new(self._key(), h.encode(), hashlib.sha256).hexdigest())

    def _policy_read(self):
        """One read: hash and parse the SAME bytes."""
        try:
            raw = open(self.policy_path, "rb").read()
        except OSError:
            raise Denied("fail closed: policy unavailable")
        try:
            pol = json.loads(raw.decode("utf-8"), object_pairs_hook=_no_dup_keys)
        except (ValueError, UnicodeDecodeError):
            pol = None
        return raw, pol

    @staticmethod
    def _policy_ok(pol):
        if not isinstance(pol, dict) or not isinstance(pol.get("gates"), dict):
            return False
        for name, g in pol["gates"].items():
            if not isinstance(g, dict) or set(g) - GATE_FIELDS:
                return False                     # an unknown setting could change a gate's meaning
            for k in ("requires_gates", "required_roles", "required_tests", "required_approvals", "allowed_actions"):
                if k in g and not (isinstance(g[k], list) and all(isinstance(x, str) for x in g[k])):
                    return False
            if "needs_review" in g and type(g["needs_review"]) is not bool:
                return False                     # null, 0, "" etc. must never switch review off
            if "needs_art_ref" in g and type(g["needs_art_ref"]) is not bool:
                return False
            if "title" in g and not isinstance(g["title"], str):
                return False
        if any(isinstance(n, str) and n.casefold().startswith(JOB_PREFIX.casefold()) for n in pol["gates"]):
            return False                         # JOB-... names belong to tapped job cards only
        if any(isinstance(x, str) and x.casefold().startswith(JOB_PREFIX.casefold())
               for g in pol["gates"].values() for x in g.get("requires_gates", [])):
            return False                         # a rulebook gate can never rest on a job a card fills in
        if "job_template" in pol:                # v0.40: the In-Flight wrapper every job card uses
            t = pol["job_template"]
            if not isinstance(t, dict) or set(t) - JOB_TEMPLATE_FIELDS:
                return False
            for k in ("requires_gates", "required_roles", "required_tests", "required_approvals", "allowed_actions"):
                if not (isinstance(t.get(k), list) and all(isinstance(x, str) for x in t[k])):
                    return False
            if t.get("needs_review") is not True or not t["required_approvals"] or not t["required_tests"]:
                return False                     # a job can never switch off the review or the final tap
            if "needs_art_ref" in t:
                return False                     # every job build cites its card; the template can't say otherwise
            if not t["requires_gates"] or any(g not in pol["gates"] for g in t["requires_gates"]):
                return False                     # every job sits behind a rulebook gate (the Pre-Flight Check)
        cap = pol.get("repair_cap", 3)
        if type(cap) is not int or cap < 1:
            return False
        deps = pol.get("approved_dependencies", [])
        if not isinstance(deps, list):
            return False
        names = []
        for d in deps:
            if not (isinstance(d, dict) and set(d) == {"name", "sha256"} and isinstance(d["name"], str)
                    and d["name"] and "/" not in d["name"] and "\\" not in d["name"] and _is_sha(d["sha256"])):
                return False                     # a dependency without a pinned digest is not approved
            names.append(d["name"].lower())
        return len(set(names)) == len(names)          # two pins for one name (any letter case) = ambiguous

    def code_fingerprints(self):
        out = {}
        for p in self.watch_files:
            try:
                with open(p, "rb") as f:
                    out[os.path.abspath(p)] = sha256_hex(f.read())
            except FileNotFoundError:
                out[os.path.abspath(p)] = "missing"
            except OSError as e:               # there but unreadable for now: not "changed", not "missing"
                raise Denied(f"fail closed: watched file {os.path.basename(p)} can't be read right now ({type(e).__name__}): retry")
        return out

    def _verify_text(self, text, key):
        if text and not text.endswith("\n"):
            raise Denied("fail closed: the record book's last line has no line ending (a torn or edited write): the owner must repair it")
        entries, prev = [], GENESIS
        lines = text.split("\n")
        if lines and lines[-1] == "":
            lines = lines[:-1]
        for n, line in enumerate(lines):
            try:
                e = json.loads(line, object_pairs_hook=_no_dup_keys)
                if not isinstance(e, dict):
                    raise TypeError
                core = {k: e[k] for k in ("seq", "ts", "type", "body", "prev")}
                h_claim, s_claim = e["hash"], e["sig"]
                if set(e) != {"seq", "ts", "type", "body", "prev", "hash", "sig"}:
                    raise Denied(f"fail closed: ledger line {n} was altered (fields outside the record format)")
            except (ValueError, KeyError, TypeError):
                raise Denied(f"fail closed: ledger line {n} unreadable")
            if core["seq"] != n or core["prev"] != prev or not isinstance(core["body"], dict) \
                    or not isinstance(core["type"], str):
                raise Denied(f"fail closed: ledger chain broken at line {n}")
            h = sha256_hex(_canon(core))
            if h != h_claim or not hmac.compare_digest(
                    hmac.new(key, h.encode(), hashlib.sha256).hexdigest(), str(s_claim)):
                raise Denied(f"fail closed: ledger line {n} was altered")
            entries.append(e)
            prev = h
        if not entries or entries[0]["type"] != "GENESIS":
            raise Denied("fail closed: ledger empty or has no start record")
        return entries

    def _read(self, skip_anchor=False):
        """Read and fully verify the ledger. Any break = fail closed."""
        if not os.path.exists(self.ledger_path):
            raise Denied("fail closed: ledger missing")
        key = self._key()
        try:
            with open(self.ledger_path, "r", encoding="utf-8", newline="") as f:
                text = f.read()
            entries = self._verify_text(text, key)
        except Denied:
            raise
        except Exception as e:
            raise Denied(f"fail closed: ledger could not be read ({type(e).__name__})")
        if not skip_anchor:
            self._check_anchor(entries)
        return entries

    def _load_anchor(self, raw=None):
        if not self.anchor_path:
            raise Denied("fail closed: no outside fingerprint copy (anchor) set")
        try:
            if raw is None:
                with open(self.anchor_path, "rb") as f:
                    raw = f.read()
            a = json.loads(raw.decode("utf-8"), object_pairs_hook=_no_dup_keys)
        except FileNotFoundError:
            raise Denied("fail closed: outside fingerprint copy (anchor) unavailable (none on file)")
        except (OSError, ValueError, UnicodeDecodeError):
            raise Denied("fail closed: outside fingerprint copy (anchor) can't be read")
        if (not isinstance(a, dict) or type(a.get("seq")) is not int or a["seq"] < 0
                or not _is_sha(a.get("hash")) or not isinstance(a.get("code"), dict)
                or not all(isinstance(k, str) and isinstance(v, str) for k, v in a["code"].items())):
            raise Denied("fail closed: outside fingerprint copy (anchor) is malformed")
        return a

    def _check_anchor(self, entries, code=None):
        a = self._load_anchor()
        if a["seq"] >= len(entries):
            raise Denied(f"ALARM: the record book is shorter than the outside copy says (records after {len(entries) - 1} are gone)")
        if entries[a["seq"]]["hash"] != a["hash"]:
            raise Denied("ALARM: the record book was rewritten (outside fingerprint no longer matches)")
        if (code if code is not None else self.code_fingerprints()) != a["code"]:
            raise Denied("ALARM: the referee's own program files or held-out fixtures changed since the outside copy")

    def _issued_before(self):
        """Was an outside copy ever issued past the book's start? A receipt for the start
        itself (a first export that was refused at its very end) doesn't count: that export
        may be retried. Every other receipt does."""
        try:
            names = os.listdir(self.anchor_store)
        except FileNotFoundError:
            return False
        except OSError as e:
            raise Denied(f"fail closed: the referee's export records can't be read ({type(e).__name__})")
        start = self._read(skip_anchor=True)[0]
        return any(n != f"{start['seq']}-{start['hash']}.json" for n in names)

    def _anchor_at_head(self, entries):
        a = self._load_anchor()
        if a["seq"] != entries[-1]["seq"] or a["hash"] != entries[-1]["hash"]:
            raise Denied(f"fail closed: outside copy is at record {a['seq']}, book is at {entries[-1]['seq']}: copy the fingerprint out first")

    def anchor(self):
        """A new outside fingerprint, issued only if the current state passes against
        the retained outside copy (first copy: only when the book holds just its start)."""
        with self._locked():
            try:
                self._load_anchor()
                first = False
            except Denied as d:
                if "none on file" not in str(d):
                    raise                             # unreadable is NOT the same as never issued
                issued_before = self._issued_before()
                if issued_before:
                    raise Denied("fail closed: an outside copy was issued before and is missing now: the owner must restore it")
                first = True
            if not first:
                self._snapshot()                      # the limit-8 guard: settle what a crash left half-finished
            if self._marker_unfinished(self._read(skip_anchor=True)):
                raise Denied("fail closed: a confirmation is unfinished: read the book first (that finishes it), then export")
            code = self.code_fingerprints()          # ONE snapshot: checked, then exported as-is
            missing = sorted(os.path.basename(k) for k, v in code.items() if v == "missing")
            raw_pol, pol = self._policy_read()
            if self._policy_ok(pol) and not self.fixture_files and \
                    any(g.get("required_tests") for g in pol["gates"].values()):
                raise Denied("fail closed: gates require tests but no held-out fixtures are configured: no outside copy issued")
            if missing:
                raise Denied(f"fail closed: watched files are missing ({', '.join(missing)}): no outside copy issued")
            if first:
                es = self._read(skip_anchor=True)
                if len(es) != 1:
                    raise Denied("fail closed: no outside copy to check against, and the book is not new")
                self._replay(es)
            else:
                es = self._read(skip_anchor=True)
                self._check_anchor(es, code=code)
                st_x = self._replay(es)
                if st_x["pending"] is not None or st_x["deciding"] is not None:
                    raise Denied("fail closed: a record is waiting for confirmation: read the book first (that finishes it), then export")
            if self._orphans(es):
                raise Denied("fail closed: a kept signed finding is still outside the book: no outside copy issued")
            if self.code_fingerprints() != code:
                raise Denied("ALARM: the referee's own program files or held-out fixtures changed during the export")
            try:
                es2 = self._sync_book_read()          # ONE open file: the book certified is the book synced
            except OSError as e:
                raise Denied(f"fail closed: the record book could not be synced for export ({type(e).__name__}): retry")
            if [e["hash"] for e in es2] != [e["hash"] for e in es] or self._marker_unfinished(es2):
                raise Denied("fail closed: the book or its confirmation state changed during the export: retry")
            if self.code_fingerprints() != code:      # once more, AFTER the book sync and reread
                raise Denied("ALARM: the referee's own program files or held-out fixtures changed during the export")
            out = {"seq": es[-1]["seq"], "hash": es[-1]["hash"], "code": code}
            issued = self.now()
            core = dict(out, issued_at=issued)
            os.makedirs(self.anchor_store, exist_ok=True)
            mac = hmac.new(self._key(), _canon(core).encode(), hashlib.sha256).hexdigest()
            path = os.path.join(self.anchor_store, f"{out['seq']}-{out['hash']}.json")
            try:
                with open(path, "rb+") as f:          # ONE handle: the bytes checked are the bytes synced
                    raw = f.read()
                    if self._anchor_issued_at(out["seq"], out["hash"], raw) is None:
                        raise Denied("ALARM: an export receipt for this book exists but is damaged or "
                                     "altered: it was NOT overwritten. The owner must check it")
                    if json.loads(raw.decode("utf-8"))["code"] != out["code"]:   # a retry certifies only
                        raise Denied("ALARM: the referee's own program files or held-out fixtures differ "   # what the
                                     "from the ones this book's export receipt was issued for")             # receipt says
                    os.fsync(f.fileno())              # a receipt left by a failed sync: forced to disk now
            except FileNotFoundError:                 # the FIRST issue time is the one that counts
                with open(path, "x", encoding="utf-8") as f:
                    f.write(_canon(dict(core, mac=mac)))
                    f.flush()
                    os.fsync(f.fileno())
            except Denied:
                raise
            except OSError as e:
                raise Denied(f"fail closed: the export receipt could not be read or synced ({type(e).__name__}): retry")
            if self.code_fingerprints() != code:      # and once more AFTER the receipt was saved
                raise Denied("ALARM: the referee's own program files or held-out fixtures changed during the export")
            es3 = self._read(skip_anchor=True)        # the CURRENT book, right before the hand-out
            if [e["hash"] for e in es3] != [e["hash"] for e in es] or self._marker_unfinished(es3):
                raise Denied("fail closed: the book or its confirmation state changed during the export: retry")
            return out

    def _receipt_fp(self, seq, h):
        """Fingerprint of an export receipt, from ONE read that is also checked for the stamp."""
        path = os.path.join(self.anchor_store, f"{seq}-{h}.json")
        try:
            with open(path, "rb") as f:
                raw = f.read()
        except FileNotFoundError:
            return "MISMATCH outside-copy receipt missing"
        except OSError as e:
            raise Denied(f"fail closed: the outside-copy receipt can't be read right now ({type(e).__name__}): retry")
        return sha256_hex(raw) if self._anchor_issued_at(seq, h, raw) is not None else "MISMATCH outside-copy receipt unstamped"

    def _anchor_issued_at(self, seq, h, raw=None):
        """When the referee issued an outside copy for (seq, hash) -- from its key-stamped
        receipt -- or None if it never did."""
        try:
            if raw is None:
                with open(os.path.join(self.anchor_store, f"{seq}-{h}.json"), "rb") as f:
                    raw = f.read()
            text = raw.decode("utf-8")
            a = json.loads(text, object_pairs_hook=_no_dup_keys)
            if type(a) is not dict or set(a) != {"seq", "hash", "code", "issued_at", "mac"}:
                return None                   # exactly the fields the referee writes: no extras
            if type(a["seq"]) is not int or type(a["hash"]) is not str or type(a["code"]) is not dict \
                    or type(a["mac"]) is not str:
                return None
            if text != _canon(a):             # byte-for-byte the form the referee writes
                return None
            core = {"seq": a["seq"], "hash": a["hash"], "code": a["code"], "issued_at": a["issued_at"]}
            good = hmac.new(self._key(), _canon(core).encode(), hashlib.sha256).hexdigest()
            if a["seq"] == seq and a["hash"] == h and hmac.compare_digest(good, a["mac"]) \
                    and type(a["issued_at"]) in (int, float) and math.isfinite(a["issued_at"]):
                return a["issued_at"]
        except (OSError, ValueError, KeyError, TypeError):
            pass
        return None

    def head(self):
        """The book's latest fingerprint -- through the same locked, recovering read as state():
        half-finished work a crash left behind is settled before any fingerprint is handed out."""
        with self._locked():
            return self._snapshot()[0][-1]["hash"]

    def install_id(self):
        """Every signature must include this: it ties a signature to THIS install.
        Once an outside copy exists, it goes through the same locked, recovering read as state()."""
        with self._locked():
            es = self._read(skip_anchor=True)
            if not isinstance(es[0]["body"], dict) or "_seq" in es[0]["body"]:
                raise Denied("fail closed: the start record carries the referee's own sequence field")
            if not _is_sha(es[0]["body"].get("install_salt")):
                raise Denied("fail closed: the start record has no install salt (an older setup): set up again")
            try:
                self._load_anchor()
            except Denied as d:
                if "none on file" not in str(d):
                    raise
                issued_before = self._issued_before()
                if issued_before:                 # same rule as anchor(): a missing copy is not a first setup
                    raise Denied("fail closed: an outside copy was issued before and is missing now: the owner must restore it")
                if len(es) != 1:                  # a first setup has nothing in the book but its start
                    raise Denied("fail closed: the book has records but no outside copy: the owner must restore it")
                return es[0]["hash"]              # before the first outside copy: nothing to recover yet
            return self._snapshot()[0][0]["hash"]

    PENDING_TYPES = ("AUTHORIZED", "CANDIDATE", "GRANT_USE")

    def _cancel(self, rec, why, entries, st=None):
        """Withdraw a record that needed confirmation. Before its DONE: VOID (it never counted).
        After its DONE: a yes is withdrawn with STALE, anything else with VOID."""
        if entries[-1]["seq"] == rec["seq"]:          # still unconfirmed: nothing was built on it
            return self._commit("VOID", {"target_seq": rec["seq"], "reason": why}, entries)
        # (no full re-read here: the inputs that just failed may make one impossible)
        if st is None:
            st = self._last_st if self._last_st is not None else self._replay(entries)
        if rec["type"] == "AUTHORIZED" and entries[-1]["type"] == "DONE" and entries[-1]["body"].get("target_seq") == rec["seq"]:
            # confirmed a moment ago and nothing built on it yet: the yes is voided outright
            return self._commit("VOID", {"target_seq": rec["seq"], "reason": why}, entries)
        if rec["type"] == "AUTHORIZED":
            gate = rec["body"]["gate"]
            hit = sorted(self._closure(st["policy"], gate))
            revoke = sorted(gid for gid, g in st["grants"].items() if g["gate"] in hit and gid not in st["revoked"])
            return self._commit("STALE", {"gate": gate, "gates": hit, "reason": why, "revoke": revoke}, entries)
        return self._commit("VOID", {"target_seq": rec["seq"], "reason": why}, entries)

    # ---------- the confirmation marker (written before DONE, removed only after the last check) ----------
    def _marker_path(self):
        return os.path.join(self.root, "confirming.json")

    # The marker is never simply deleted. It says either OPEN (a confirmation is under way for
    # this record) or FINISHED (the newest confirmation in the book finished cleanly). A DONE in
    # the book with no marker at all, a damaged marker, or a marker that names the wrong record
    # all count as "never cleanly finished" (fail closed): the newest confirmation is withdrawn.
    def _marker_bytes(self, rec, finished, key=None, closing=None):
        m = {"seq": rec["seq"], "hash": rec["hash"]}
        if finished:
            m["finished"] = True
            if closing is not None:            # recovery: the newest record it closed over (its withdrawal)
                m["closing"] = [closing["seq"], closing["hash"]]
            m["mac"] = hmac.new(key if key is not None else self._key(), _canon(m).encode(), hashlib.sha256).hexdigest()
        return _canon(m).encode("utf-8")

    def _prepare_marker(self, rec, finished, key=None, closing=None):
        """Write (and sync) the side file for a marker; nothing is published yet. A failed
        write or sync never leaves the side file behind."""
        tmp = self._marker_path() + (".fin.tmp" if finished else ".tmp")
        try:
            with open(tmp, "wb") as f:
                f.write(self._marker_bytes(rec, finished, key, closing))
                f.flush()
                os.fsync(f.fileno())
        except BaseException:
            try:
                os.remove(tmp)
            except OSError:
                pass
            raise
        return tmp

    def _write_marker(self, rec, finished, key=None, closing=None):
        _publish(self._prepare_marker(rec, finished, key, closing), self._marker_path())   # all or nothing, and durable:
        # never a half-written marker, never one a power cut can quietly undo

    def _set_marker(self, rec):
        self._write_marker(rec, finished=False)

    def _close_marker(self, rec, entries=None):
        """Only once the record book is synced to disk (so whatever withdrawal it holds is
        durable) is the marker turned to FINISHED for rec. A failed sync raises: it stays OPEN.
        v0.27: the book is read, verified and synced through ONE open file, and must still hold
        every record this call decided on (its withdrawal included): a book that went back to
        an earlier version never gets a FINISHED marker."""
        key = self._key()
        try:
            es = self._sync_book_read(key)
        except Denied as d:
            raise OSError(str(d))
        if entries is not None and [e["hash"] for e in es[:len(entries)]] != [e["hash"] for e in entries]:
            raise OSError("the record book changed while the confirmation was being closed")
        last = (entries if entries is not None else es)[-1]
        self._write_marker(rec, finished=True, key=key, closing=last)   # names what it closed over

    def _marker_open(self):
        """True if a confirmation is marked as under way (or the marker is damaged)."""
        try:
            m = self._read_marker()
        except Denied:
            return True
        return m is not None and not m.get("finished")

    def _marker_unfinished(self, entries):
        """Would the next read have to withdraw something? (OPEN or damaged marker, a DONE with
        no marker, or a FINISHED marker that does not name the newest confirmation.)"""
        m = self._read_marker()
        last_done = next((e for e in reversed(entries) if e["type"] == "DONE"), None)
        if m is None:
            return last_done is not None
        if m.get("torn") or not m.get("finished"):
            return True
        return last_done is not None and not self._names_done(m, last_done, entries)

    def _names_done(self, m, last_done, entries):
        t = last_done["body"].get("target_seq")
        if not (type(t) is int and t == m.get("seq") and 0 <= t < len(entries) and entries[t]["hash"] == m.get("hash")):
            return False
        if "closing" in m:                 # a recovery marker: what it closed over must still be in the book
            cs, ch = m["closing"]
            return 0 <= cs < len(entries) and entries[cs]["hash"] == ch
        return not self._consumed_names(m)  # a normal marker: its last step (the clean-up) must have run

    def _consumed_names(self, m):
        """Is the moved-aside OPEN marker for this same record still there? It is removed only
        AFTER the last clock check following publication: if it is still there, the call never
        got that far, so the FINISHED marker proves nothing."""
        try:
            with open(self._marker_path() + ".consumed", "rb") as f:
                cm = json.loads(f.read().decode("utf-8"), object_pairs_hook=_no_dup_keys)
        except FileNotFoundError:
            return False
        except OSError as e:
            raise Denied(f"fail closed: a confirmation file can't be read right now ({type(e).__name__}): retry")
        except (ValueError, UnicodeDecodeError):
            return True                    # unreadable: treated as present (fail closed)
        return not isinstance(cm, dict) or (cm.get("seq") == m.get("seq") and cm.get("hash") == m.get("hash"))

    def _sync_book_read(self, key=None):
        """Read, verify and force the record book to disk through ONE open file. A failed sync
        raises OSError; a book that doesn't verify (with `key`, if given) raises Denied."""
        with open(self.ledger_path, "rb+") as f:
            raw = f.read()
            if self._test_hook_fsync:
                hook, self._test_hook_fsync = self._test_hook_fsync, None
                hook()
            os.fsync(f.fileno())
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            raise Denied("fail closed: ledger could not be read (UnicodeDecodeError)")
        return self._verify_text(text, key if key is not None else self._key())

    def _sync_book(self):
        """Force the record book to disk. A failed sync raises."""
        with open(self.ledger_path, "rb+") as f:
            if self._test_hook_fsync:
                hook, self._test_hook_fsync = self._test_hook_fsync, None
                hook()
            os.fsync(f.fileno())

    def _marker_names(self, rec):
        """True only if the published marker is intact and names exactly this record."""
        try:
            m = self._read_marker()
        except Denied:
            return False
        return bool(m) and not m.get("torn") and not m.get("finished") \
            and m.get("seq") == rec["seq"] and m.get("hash") == rec["hash"]

    def _read_marker(self):
        """The record whose confirmation was started but not cleanly finished, or None."""
        try:
            with open(self._marker_path(), "rb") as f:
                raw = f.read()
        except FileNotFoundError:
            return None
        except OSError as e:
            raise Denied(f"fail closed: the confirmation marker can't be read right now ({type(e).__name__}): retry")
        try:
            m = json.loads(raw.decode("utf-8"), object_pairs_hook=_no_dup_keys)
            if type(m.get("seq")) is not int or m["seq"] < 0 or not _is_sha(m.get("hash")) \
                    or set(m) - {"seq", "hash", "finished", "mac", "closing"} or m.get("finished", True) is not True:
                raise ValueError
            if "closing" in m:
                c = m["closing"]
                if not m.get("finished") or type(c) is not list or len(c) != 2 or type(c[0]) is not int \
                        or c[0] < 0 or not _is_sha(c[1]):
                    raise ValueError
            if m.get("finished"):          # FINISHED must carry the referee's stamp: nobody else can say it
                core_d = {"seq": m["seq"], "hash": m["hash"], "finished": True}
                if "closing" in m:
                    core_d["closing"] = m["closing"]
                core = _canon(core_d)
                good = hmac.new(self._key(), core.encode(), hashlib.sha256).hexdigest()
                if not hmac.compare_digest(good, str(m.get("mac"))):
                    raise ValueError
            return m
        except Denied:
            raise
        except Exception:
            return {"torn": True}

    def _finish_marker(self, entries):
        """A confirmation that was started and never cleanly finished (a crash, a disk error,
        or a read that failed) does not count: its record is withdrawn, then the marker goes."""
        for side in (".fin.tmp", ".tmp"):        # side files of an interrupted confirmation are thrown
            try:                                  # away before anything is decided
                os.remove(self._marker_path() + side)
            except FileNotFoundError:
                pass
            except OSError as e:
                raise Denied(f"fail closed: a leftover confirmation file can't be cleared right now ({type(e).__name__}): retry")
        m = self._read_marker()
        last_done = next((e for e in reversed(entries) if e["type"] == "DONE"), None)
        if m is None:
            if last_done is None:
                return False                      # nothing has ever been confirmed
            m = {"torn": True}                    # a DONE with no marker: never cleanly finished
        elif m.get("finished"):
            if last_done is not None and self._names_done(m, last_done, entries):
                return False                      # the newest confirmation finished cleanly
            m = {"torn": True}                    # FINISHED for the wrong record: fail closed
        if not m.get("torn"):
            target = entries[m["seq"]] if 0 <= m["seq"] < len(entries) else None
            if target is None or target["hash"] != m["hash"] or target["type"] not in self.PENDING_TYPES:
                m = {"torn": True}                # names nothing pending: handled as a damaged marker
        if not m.get("torn"):
            # the marker must name THE outstanding confirmation: the record the newest DONE
            # confirms, or the newest record awaiting confirmation (its DONE never written)
            newest_pending = next((e for e in reversed(entries) if e["type"] in self.PENDING_TYPES), None)
            newer_waiting = newest_pending is not None and (last_done is None or newest_pending["seq"] > last_done["seq"])
            named_by_done = (last_done is not None and last_done["body"].get("target_seq") == target["seq"]
                             and not newer_waiting)       # a newer record still waiting comes first
            undone = newest_pending is target and newer_waiting
            if not (named_by_done or undone):
                m = {"torn": True}        # identity uncertain: fail closed, as for a damaged marker
        if m.get("torn"):
            # can't tell which confirmation it was: the newest one in the book is treated as
            # unfinished (fail closed: at worst a finished step has to be done again)
            later = last_done is not None and any(e["type"] in self.PENDING_TYPES and e["seq"] > last_done["seq"] for e in entries)
            if last_done is None or later:
                try:
                    if last_done is None:
                        os.remove(self._marker_path())
                    else:                         # the newer record still waiting is handled by the normal read
                        self._close_marker(entries[last_done["body"]["target_seq"]], entries)
                except FileNotFoundError:
                    pass
                except OSError as e:
                    raise Denied(f"fail closed: the confirmation marker can't be cleared right now ({type(e).__name__}): retry")
                return False
            t = entries[last_done["body"]["target_seq"]]
            m = {"seq": t["seq"], "hash": t["hash"]}
        target = entries[m["seq"]]
        st = self._replay(entries, skip={target["seq"]} if target["type"] == "CANDIDATE" else ())
        why = "its confirmation was never cleanly finished"
        self._last_write_clean = True
        if st["pending"] is not None and st["pending"]["seq"] == target["seq"]:
            self._commit("VOID", {"target_seq": target["seq"], "reason": why}, entries)
        elif target["type"] == "AUTHORIZED":
            a = st["authorized"].get(target["body"]["gate"])
            if a and a["_seq"] == target["seq"] and target["body"]["gate"] not in st["stale"]:
                self._cancel(target, why, entries, st=st)
        elif target["seq"] not in st["voided"]:
            self._cancel(target, why, entries, st=st)
        if not self._last_write_clean:
            # the withdrawal is on the page but not confirmed on disk: the marker stays, so after
            # a power cut the next read re-verifies and withdraws it again
            raise Denied("fail closed: the withdrawal of an unfinished confirmation could not be synced to disk: retry")
        try:
            self._close_marker(target, entries)
        except OSError as e:
            raise Denied(f"fail closed: the confirmation marker can't be cleared right now ({type(e).__name__}): retry")
        return True

    def _baseline_ok(self, fp0, entries, at_head=False):
        """The starting fingerprints of a decision must match what is ON RECORD: the policy the
        book was set up with, and an outside copy (read once, these exact bytes) that agrees with
        the verified book and lists exactly these watched files."""
        if fp0.get("policy") != entries[0]["body"].get("policy_sha256"):
            raise Denied("fail closed: policy file changed since setup")
        if not self.anchor_path:
            return
        try:
            with open(self.anchor_path, "rb") as f:
                raw = f.read()
        except OSError as e:
            raise Denied(f"fail closed: outside fingerprint copy (anchor) can't be read right now ({type(e).__name__}): retry")
        if sha256_hex(raw) != fp0.get("anchor"):
            raise Denied("fail closed: the outside copy changed during this decision: retry")
        a = self._load_anchor(raw)
        if a["seq"] >= len(entries) or entries[a["seq"]]["hash"] != a["hash"]:
            raise Denied("ALARM: the outside copy no longer matches the record book")
        if at_head and (a["seq"] != entries[-1]["seq"] or a["hash"] != entries[-1]["hash"]):
            raise Denied(f"fail closed: outside copy is at record {a['seq']}, book is at {entries[-1]['seq']}: "
                         f"copy the fingerprint out first")
        code_now = {k[len("program "):]: v for k, v in fp0.items() if k.startswith("program ")}
        if code_now != a["code"]:
            raise Denied("ALARM: the referee's own program files or held-out fixtures changed since the outside copy")

    def _moved(self, st, fp0, inputs, typ, entries):
        """Everything the record rests on, compared again. A list of what moved, or []."""
        book_ok = self._book_matches(entries)   # the book first (every record type)...
        try:
            fp = inputs(st)                   # ...then the evidence: a loss during the book read is seen
        except Denied as d:                   # an input that can't be read now never matches
            fp = dict(fp0, **{f"unreadable: {str(d).replace('fail closed: ', '')}": "x"})
        book_ok = self._book_matches(entries) and book_ok   # ...and the book AGAIN, after the evidence
        if not book_ok:
            fp = dict(fp, **{"record book": "changed or unreadable"})
        return sorted(k for k in set(fp0) | set(fp) if fp0.get(k) != fp.get(k))

    def _commit(self, typ, body, entries, recheck=None, ts=None, inputs=None, after_ok=None, same_as=None):
        """Append one record on top of the snapshot the caller decided on, on ONE open
        file handle: re-read and verify the book through that handle, read the clock,
        fingerprint every input the decision rests on, re-run the decision (if any) on
        exactly what was read, at exactly that time, then append. For ordinary records
        the inputs are fingerprinted again after the append; if anything moved, the
        caller gets NO and an incident is written (later reads re-check those inputs)."""
        if self._test_hook_before_commit:
            hook, self._test_hook_before_commit = self._test_hook_before_commit, None
            hook()
        key = self._key()
        try:
            f = open(self.ledger_path, "r+", encoding="utf-8", newline="")
        except OSError as e:
            raise Denied(f"fail closed: could not open the record book ({type(e).__name__})")
        st, fp0 = None, None
        with f:
            try:
                text = f.read()
            except (OSError, ValueError) as e:
                raise Denied(f"fail closed: the record book could not be read ({type(e).__name__})")
            now_entries = self._verify_text(text, key)
            if text and not text.endswith("\n"):
                raise Denied("fail closed: the record book's last line has no line ending (a torn or edited write): the owner must repair it")
            if len(now_entries) != len(entries) or now_entries[-1]["hash"] != entries[-1]["hash"]:
                raise Denied("fail closed: the record book changed underneath this decision (retry)")
            if recheck is not None:
                self._check_anchor(now_entries)
                st = self._replay(now_entries)
                fp0 = inputs(st) if inputs else None
                bad_fp = sorted(f"{k} ({'missing' if str(v).endswith(' missing') else 'changed'})"
                                for k, v in (fp0 or {}).items() if str(v).startswith("MISMATCH"))
                if bad_fp:                         # missing or changed before this decision: never a baseline
                    raise Denied(f"fail closed: {', '.join(bad_fp)}: does not match its recorded fingerprint")
                if fp0 is not None:                # the baseline itself must match the setup record and the
                    self._baseline_ok(fp0, now_entries, at_head=(typ == "DECIDING"))   # outside copy (a decision:
                                                      # these exact bytes at the head), not just each later reading
                if same_as is not None and fp0 != same_as:    # e.g. the yes vs. its decision
                    moved0 = sorted(k for k in set(fp0) | set(same_as) if fp0.get(k) != same_as.get(k))
                    raise Denied(f"fail closed: inputs changed between the decision and this record ({', '.join(moved0)})")
                ts = self.now()                   # read last: the time this record is checked at AND stamped with
                bad = recheck(st, now_entries, ts)
                if bad:
                    raise Denied(bad)
                if self._test_hook_after_recheck:
                    hook, self._test_hook_after_recheck = self._test_hook_after_recheck, None
                    hook()
            elif ts is None:
                ts = self.now()
            body = self._secret_safe(typ, body)
            core = {"seq": len(now_entries), "ts": ts, "type": typ, "body": body,
                    "prev": now_entries[-1]["hash"]}
            rec = self._stamp(core)
            try:
                f.seek(0, 2)
                f.write(_canon(rec) + "\n")
                f.flush()
                if self._test_hook_fsync:
                    hook, self._test_hook_fsync = self._test_hook_fsync, None
                    hook()
                os.fsync(f.fileno())
            except OSError as e:
                write_error = e
            else:
                write_error = None
        self._last_write_clean = write_error is None
        if write_error is not None:
            # the line may or may not be on disk: the answer must match what the book really says
            landed = self._landed(rec)
            if landed is None:
                raise Denied(f"ALARM: a write to the record book failed ({type(write_error).__name__}) and the book can't be read back")
            if not landed:
                raise Denied(f"fail closed: could not write the record book ({type(write_error).__name__})")
            entries.append(rec)
            if typ in self.PENDING_TYPES:
                # on the page but not confirmed on disk: it never counts
                self._cancel(rec, f"its write could not be confirmed on disk ({type(write_error).__name__})", entries)
                raise Denied(f"fail closed: the {typ} write could not be confirmed on disk "
                             f"({type(write_error).__name__}): it does not count")
            if typ == "DONE":
                target = next(e for e in entries if e["seq"] == body["target_seq"])
                self._cancel(target, f"its confirmation could not be synced to disk ({type(write_error).__name__})", entries)
                raise Denied(f"fail closed: the confirmation could not be synced to disk "
                             f"({type(write_error).__name__}): the {target['type']} was withdrawn")
        else:
            entries.append(rec)
        main_clean = write_error is None
        self._last_st, self._last_fp0 = st, fp0
        if inputs is not None and st is not None and typ != "DECIDING":
            attr = "_test_hook_after_yes" if typ == "AUTHORIZED" else "_test_hook_after_write"
            if getattr(self, attr):
                hook = getattr(self, attr); setattr(self, attr, None)
                hook()
            moved = self._moved(st, fp0, inputs, typ, entries)
            if moved:
                why = f"inputs changed while the {typ} record was being written ({', '.join(moved)})"
                if typ in self.PENDING_TYPES:     # never confirmed: it never counted
                    self._cancel(rec, why, entries)
                self._commit("INCIDENT", {"what": "ALARM: " + why, "type": typ}, entries)
                raise Denied(f"fail closed: {why}" + (": no yes was given" if typ == "AUTHORIZED" else ""))
        if typ in self.PENDING_TYPES:
            problem = after_ok(rec) if after_ok else None
            if problem:
                self._cancel(rec, problem, entries)
                raise Denied(problem)
            # a marker goes down BEFORE the DONE line and comes up only after the last check:
            # a crash, a disk error or an unreadable book anywhere in between, and the next
            # call withdraws the record
            try:
                self._set_marker(rec)
            except OSError as e:
                self._cancel(rec, f"its confirmation could not be started ({type(e).__name__})", entries)
                raise Denied(f"fail closed: the {typ} could not be confirmed ({type(e).__name__}): it does not count")
            st_used = st
            self._commit("DONE", {"target_seq": rec["seq"]}, entries)
            self._last_st, self._last_fp0 = st_used, fp0      # (the DONE write reset them)
            # the book is forced to disk FIRST; only then the last comparison and the last clock
            # check; then the marker is lifted. Nothing that can block sits between the last
            # checks and the answer (the remaining instant is accepted limit 7).
            try:
                self._sync_book()
            except OSError as e:          # the marker stays: the next read withdraws it again
                self._cancel(rec, f"its confirmation could not be synced to disk ({type(e).__name__})", entries, st=st_used)
                raise Denied(f"fail closed: the {typ} could not be confirmed ({type(e).__name__}): withdrawn")
            # v0.26: NO stamped FINISHED exists anywhere before the last checks pass: a stamped
            # marker is itself the proof that the checks finished (it is written right after them)
            if self._test_hook_after_marker:
                hook, self._test_hook_after_marker = self._test_hook_after_marker, None
                hook()
            marker_ok = self._marker_names(rec)          # the guard itself must still be in place
            consumed = self._marker_path() + ".consumed"
            if marker_ok:
                # the OPEN marker is MOVED aside now (that fails if it vanished at any point since it
                # was read) and checked; FINISHED takes its place only after the last checks below. A
                # crash from here on leaves a DONE with no marker: never counted (fail closed)
                try:
                    os.replace(self._marker_path(), consumed)
                    with open(consumed, "rb") as f:
                        cm = json.loads(f.read().decode("utf-8"), object_pairs_hook=_no_dup_keys)
                    marker_ok = (isinstance(cm, dict) and not cm.get("finished")
                                 and cm.get("seq") == rec["seq"] and cm.get("hash") == rec["hash"])
                except (OSError, ValueError, UnicodeDecodeError):
                    marker_ok = False
            late = self._moved(st_used, fp0, inputs, typ, entries) if (inputs is not None and st_used is not None) else []
            if not marker_ok:
                late = sorted(late + ["confirmation marker"])
            problem = (f"inputs changed while the {typ} was being confirmed ({', '.join(late)})" if late
                       else None)             # v0.27: the clock is checked LAST, right before the swap-in
            if problem:
                if not marker_ok:
                    try:
                        self._set_marker(rec)    # put the guard back before withdrawing (if this
                    except OSError:              # fails, a DONE with no marker still never counts)
                        pass
                self._cancel(rec, problem, entries, st=st_used)
                withdrawn_safely = self._last_write_clean
                if late:
                    self._commit("INCIDENT", {"what": "ALARM: " + problem, "type": typ}, entries)
                if withdrawn_safely:          # otherwise the marker stays OPEN: after a power cut
                    try:                      # the next read re-verifies and withdraws it again
                        self._close_marker(rec, entries)
                    except OSError:
                        pass
                raise Denied(f"fail closed: {problem}" + (": the yes was withdrawn" if typ == "AUTHORIZED" else ""))
            key_used = self._key()                    # ONE key: the one the book must verify under
            expect = self._marker_bytes(rec, finished=True, key=key_used)
            fin_tmp = self._marker_path() + ".fin.tmp"
            try:                          # the answer itself (limit 7):
                self._prepare_marker(rec, finished=True, key=key_used)   # staged after the evidence checks
                with open(fin_tmp, "rb") as f:            # publish EXACTLY what was prepared ...
                    if f.read() != expect:
                        raise OSError("the prepared FINISHED marker changed before it was published")
                clock = after_ok(rec) if after_ok else None   # the clock LAST, straight before the swap-in
                if clock:
                    raise _LateProblem(clock)
                _publish(fin_tmp, self._marker_path())
                with open(self._marker_path(), "rb") as f:  # ... and confirm EXACTLY that is in place
                    if f.read() != expect:
                        raise OSError("the published FINISHED marker is not the one prepared")
                try:                                        # the book still verifies under THAT key and
                    es_k = self._sync_book_read(key_used)   # still holds every record decided on
                except Denied as d:
                    raise OSError(str(d))
                if [e["hash"] for e in es_k[:len(entries)]] != [e["hash"] for e in entries]:
                    raise OSError("the record book changed while the yes was being published")
                late_clock = after_ok(rec) if after_ok else None   # and the clock once more, AFTER it
                if late_clock:
                    raise _LateProblem(late_clock)
                os.remove(consumed)       # the LAST step: a FINISHED marker counts only once this is gone
            except (OSError, _LateProblem) as e:   # the next call would withdraw it: never answer yes now
                try:
                    os.remove(fin_tmp)
                except OSError:
                    pass
                try:
                    self._set_marker(rec)    # the OPEN guard first (a half-done publish must not stand)
                except OSError:
                    try:                     # last resort: no FINISHED may survive a failed call
                        os.replace(self._marker_path(), self._marker_path() + ".withdrawn")
                    except OSError:
                        try:
                            os.remove(self._marker_path())
                        except OSError:
                            pass
                if isinstance(e, _LateProblem):
                    self._cancel(rec, str(e), entries, st=st_used)
                    raise Denied(f"fail closed: {e}" + (": the yes was withdrawn" if typ == "AUTHORIZED" else ""))
                self._cancel(rec, f"its confirmation marker could not be cleared ({type(e).__name__})", entries, st=st_used)
                raise Denied(f"fail closed: the {typ} could not be confirmed ({type(e).__name__}): withdrawn")
        self._main_write_clean = main_clean
        return rec

    INTERNAL_TYPES = ("INCIDENT", "VOID", "STALE", "ABANDONED", "DONE", "DECIDING")

    @staticmethod
    def _secret_in(v):
        """Each decoded value (and key) on its own: JSON escaping can't hide a setting."""
        if isinstance(v, str):
            return secret_found(v)
        if isinstance(v, dict):
            for k, x in v.items():
                hit = secret_found(str(k)) or Referee._secret_in(x)
                if hit:
                    return hit
        if isinstance(v, list):
            for x in v:
                hit = Referee._secret_in(x)
                if hit:
                    return hit
        return None

    def _secret_safe(self, typ, body):
        """Nothing that looks like a password or key ever goes into the book. A caller's record
        holding one is refused; the referee's own diagnostic records have it blanked out (they
        are notes, not evidence, and must never be stopped)."""
        if not self._secret_in(body):
            return body
        if typ not in self.INTERNAL_TYPES:
            raise Denied(f"refused: this {typ} record looks like it contains a password or key. Remove it and "
                         f"try again; nothing was written")
        def scrub(v):
            if isinstance(v, str):                # the WHOLE text goes: a key block's body, a tail
                return "[secret removed]" if secret_found(v) else v   # after a match, nothing is left
            if isinstance(v, dict):
                return {k: scrub(x) for k, x in v.items()}
            if isinstance(v, list):
                return [scrub(x) for x in v]
            return v
        return scrub(body)

    def _landed(self, rec):
        """After a failed write: True if the book ends with exactly this record, False if
        it ends at the record before, None if the book can't be read or is something else."""
        try:
            with open(self.ledger_path, "r", encoding="utf-8", newline="") as f:
                text = f.read()
            if not text.endswith("\n"):
                return None
            es = self._verify_text(text, self._key())
        except (Denied, OSError, ValueError):
            return None
        if es[-1]["hash"] == rec["hash"] and es[-1]["seq"] == rec["seq"]:
            return True
        if es[-1]["seq"] == rec["seq"] - 1 and es[-1]["hash"] == rec["prev"]:
            return False
        return None

    def _book_matches(self, entries):
        """The record book on disk is exactly what this call wrote, and the key is the same."""
        try:
            with open(self.ledger_path, "r", encoding="utf-8", newline="") as f:
                text = f.read()
            es = self._verify_text(text, self._key())
        except (Denied, OSError, ValueError):
            return False
        return len(es) == len(entries) and es[-1]["hash"] == entries[-1]["hash"]

    def _inputs(self, st, typ, b):
        """Fingerprints of everything outside the book that this record rests on."""
        def fp(path):
            try:
                with open(path, "rb") as f:
                    return sha256_hex(f.read())
            except (FileNotFoundError, TypeError):
                return "missing"
            except OSError as e:               # exists but can't be read now: never "unchanged"
                raise Denied(f"fail closed: {os.path.basename(str(path))} can't be read right now ({type(e).__name__}): retry")
        out = {"policy": fp(self.policy_path), "anchor": fp(self.anchor_path) if self.anchor_path else "none",
               "referee key": fp(self.key_path)}
        for k, v in self.code_fingerprints().items():
            out["program " + os.path.abspath(k)] = v        # full path: two files with one name stay apart
        def fp_req(path, what, expect):
            try:
                with open(path, "rb") as f:
                    h = sha256_hex(f.read())
            except OSError as e:
                raise Denied(f"fail closed: {what} is missing or unreadable ({type(e).__name__})")
            if h != expect:                # compared to the record, never just to an earlier read
                raise Denied(f"fail closed: {what} does not match its recorded fingerprint")
            return h
        def fp_chk(path, what, expect):
            h = fp(path)                   # a required file that is missing or no longer matches its
            return h if h == expect else f"MISMATCH {what} {h}"   # record is marked: never a clean baseline
        if typ in ("GRANT_USE", "CANDIDATE", "AUTHORIZED"):
            gate = b.get("gate") if typ == "AUTHORIZED" else st["grants"].get(b.get("grant_id"), {}).get("gate")
            for pre in self._upstream(st, gate):
                a = st["authorized"].get(pre)
                if not a or pre in st["stale"]:
                    continue
                cid = a["candidate_id"]
                out[f"{pre} stored build"] = fp_req(os.path.join(self.store, str(a.get("artifact_sha256"))),
                                                    f"{pre}'s stored build", a.get("artifact_sha256"))
                pc = st["candidates"].get(cid, {})
                if pc.get("art_ref"):
                    out[f"{pre} art copy"] = fp_req(os.path.join(self.art_store, str(pc["art_ref"])),
                                                    f"{pre}'s art copy", pc["art_ref"])
                for t in st["policy"]["gates"].get(pre, {}).get("required_tests", []):
                    r = st["results"].get((cid, t))
                    if r:
                        out[f"{pre} kept result {t}"] = fp_req(self._receipt_path("RESULT", r), f"{pre}'s kept result {t}", self._receipt_id("RESULT", r))
                        out[f"{pre} raw log {t}"] = fp_req(os.path.join(self.evidence_store, r["evidence_sha256"]), f"{pre}'s raw log {t}", r["evidence_sha256"])
                for r in st["reviews"].get((cid, pre), []):
                    out[f"{pre} kept review {r['_seq']}"] = fp_req(self._receipt_path("REVIEW", r), f"{pre}'s kept review", self._receipt_id("REVIEW", r))
                for ap in st["approvals"].get((pre, cid), []):
                    out[f"{pre} kept approval {ap['_seq']}"] = fp_req(self._ap_receipt(ap)[0], f"{pre}'s kept approval", self._ap_receipt(ap)[1])
        if typ == "CANDIDATE":
            out["stored build"] = fp_chk(os.path.join(self.store, b["artifact_sha256"]), "the stored build", b["artifact_sha256"])
        if typ == "RESULT":
            out["raw log"] = fp_chk(os.path.join(self.evidence_store, b["evidence_sha256"]), "the raw log", b["evidence_sha256"])
            rc = st["candidates"].get(b.get("candidate_id"), {})
            if rc.get("artifact_sha256"):
                out["stored build"] = fp_chk(os.path.join(self.store, rc["artifact_sha256"]), "the stored build",
                                             rc["artifact_sha256"])
        if typ == "APPROVAL" and b.get("art_ref"):
            out["art copy"] = fp_chk(os.path.join(self.art_store, str(b["art_ref"])), "the art copy", str(b["art_ref"]))
        if typ in self.RECEIPT_TYPES:
            out["kept copy"] = fp_chk(self._receipt_path(typ, b), "the kept copy", self._receipt_id(typ, b))
        if typ == "CANDIDATE" and b.get("art_ref"):
            out["art copy"] = fp_chk(os.path.join(self.art_store, str(b["art_ref"])), "the art copy", str(b["art_ref"]))
        if typ == "AUTHORIZED":
            out["outside-copy receipt"] = self._receipt_fp(b.get("anchor_seq"), b.get("anchor_hash"))
            cand = st["candidates"].get(b["candidate_id"], {})
            if cand.get("art_ref"):
                out["art copy"] = fp_chk(os.path.join(self.art_store, str(cand["art_ref"])), "the art copy", str(cand["art_ref"]))
            out["stored build"] = fp_chk(os.path.join(self.store, cand.get("artifact_sha256", "x")), "the stored build",
                                         cand.get("artifact_sha256"))
            g = st["policy"]["gates"].get(b["gate"], {})
            for t in g.get("required_tests", []):
                r = st["results"].get((b["candidate_id"], t))
                if r:
                    out[f"raw log {t}"] = fp_chk(os.path.join(self.evidence_store, r["evidence_sha256"]), f"raw log {t}", r["evidence_sha256"])
                    out[f"kept result {t}"] = fp_chk(self._receipt_path("RESULT", r), f"kept result {t}", self._receipt_id("RESULT", r))
            for r in st["reviews"].get((b["candidate_id"], b["gate"]), []):
                out[f"kept review {r['_seq']}"] = fp_chk(self._receipt_path("REVIEW", r), "a kept review", self._receipt_id("REVIEW", r))
            for a in st["approvals"].get((b["gate"], b["candidate_id"]), []):
                out[f"kept approval {a['_seq']}"] = fp_chk(self._ap_receipt(a)[0], "a kept approval", self._ap_receipt(a)[1])
        return out

    # ---------- kept copies of signed findings (outside the book) ----------
    RECEIPT_TYPES = ("RESULT", "REVIEW", "APPROVAL", "APPROVAL_BATCH")

    def _ap_receipt(self, ap):
        """An approval's kept copy: its own, or the whole tapped report it came in."""
        typ, body = ap.get("_receipt") or ("APPROVAL", ap)
        return self._receipt_path(typ, body), self._receipt_id(typ, body)

    @staticmethod
    def _receipt_text(typ, b):
        return _canon({"type": typ, "body": {k: v for k, v in b.items() if not k.startswith("_")}})

    def _receipt_id(self, typ, b):
        return sha256_hex(self._receipt_text(typ, b))

    def _receipt_path(self, typ, b):
        return os.path.join(self.record_store, f"{typ}-{self._receipt_id(typ, b)}.json")

    KEPT_TMP = ".tmp-"                    # half-written kept copies: never under their final name

    def _keep_record(self, typ, body):
        """The kept copy appears under its final name WHOLE or not at all: written to a hidden temp
        name, forced to disk, then renamed in one step. A crash leaves at most a temp file, which
        every reader ignores (it was never a kept copy)."""
        os.makedirs(self.record_store, exist_ok=True)
        path = self._receipt_path(typ, body)
        if not os.path.exists(path):
            tmp = os.path.join(self.record_store, self.KEPT_TMP + secrets.token_hex(8))
            try:
                with open(tmp, "x", encoding="utf-8", newline="\n") as f:
                    f.write(self._receipt_text(typ, body))
                    f.flush()
                    os.fsync(f.fileno())
                os.replace(tmp, path)             # same name = same bytes (the name is their fingerprint)
                if os.name != "nt":
                    fd = os.open(self.record_store, os.O_RDONLY)
                    try:
                        _DIR_FSYNC(fd)
                    finally:
                        os.close(fd)
            except OSError as e:
                raise Denied(f"fail closed: the kept copy of this {typ} could not be written ({type(e).__name__}): retry")
            finally:
                try:
                    if os.path.exists(tmp):
                        os.remove(tmp)
                except OSError:
                    pass
        try:                                      # ONE open file: the bytes checked are the bytes synced
            ok = _verify_sync(path, self._receipt_id(typ, body))
        except OSError:
            ok = False
        if not ok:
            raise Denied(f"fail closed: the kept copy of this {typ} could not be written and read back")

    def _kept_tap(self, st, typ, body):
        """(who, counter, gates) only if this kept approval (or report) is a genuine tap: a registered
        person's security key, exactly the signed fields (single) or exactly {by, sig} (report), the tap
        verifying over exactly those fields (or that list) and THIS install, every item well formed
        (approve/reject, a one-time number of 16+ characters; a report: no repeats, no art gate, no
        art_ref), and that person allowed to approve at every gate it names. The counter is returned,
        not checked (an old but genuine tap is still that person's decision). Otherwise None. Never raises."""
        try:
            if not isinstance(body, dict):
                return None
            who = body.get("by")
            a = st["actors"].get(who) if isinstance(who, str) else None
            if not a or a.get("kind") != "human" or a.get("signer") != "webauthn":
                return None
            if typ == "APPROVAL":
                if set(body) != set(APPROVAL_KEYS) | {"by", "sig"}:
                    return None
                items = [{k: body[k] for k in APPROVAL_KEYS}]
                msg = _canon(dict(items[0], install=st["install"])).encode()
                ok, c, _w = webauthn_check(a, msg, body["sig"])
                if not ok:
                    return None
                it = items[0]
                if not (it["decision"] in ("approve", "reject") and isinstance(it["nonce"], str)
                        and len(it["nonce"]) >= 16 and isinstance(it["gate"], str) and isinstance(it["candidate_id"], str)):
                    return None
            else:
                if set(body) != {"by", "sig"}:
                    return None
                try:
                    who, items, c = self._batch_items(st, body, check_counter=False)
                except Denied:
                    return None
            for it in items:
                g = st["policy"]["gates"].get(it["gate"])
                if not g or a.get("role") not in g.get("required_approvals", []):
                    return None
                if g.get("job_card_sha256") is not None and (typ != "APPROVAL" or it.get("art_ref") != g["job_card_sha256"]):
                    return None                    # a job decision counts only for the card it cites
            return who, c, sorted({it["gate"] for it in items})
        except Exception:
            return None

    APPROVAL_WAIT_PHRASES = ("the referee has no copy of that art revision",)

    @classmethod
    def _approval_waits(cls, msg):
        """Does a kept approval/report's refusal look like a passing problem (wait and retry) rather than a
        rule (hold)? Only the referee's own fixed wording counts: a message that STARTS with ALARM or
        "fail closed" (file and book problems), the same at the start of a report item, or a fixed
        missing-art phrase. Nothing is removed from the text, so a name can't erase a marker; a name that
        imitates one can only make it wait (fail closed), never make it count."""
        heads = [msg]
        k = msg.find("(item ")
        if k >= 0:
            c = msg.find(": ", k)
            if c >= 0:
                heads.append(msg[c + 2:])
        if any(h.startswith(("ALARM", "fail closed")) for h in heads):
            return True
        return any(p in msg for p in cls.APPROVAL_WAIT_PHRASES)

    def _check_incident_receipt(self, st, b, ts=None, n=None):
        """An incident that names a kept approval or report (it set it aside, or holds its gates) is re-checked
        against that kept file on EVERY read, with the state as it was when it was written:
        - a hold needs the kept file, a genuine tap (_kept_tap), and the same person, counter and gates,
          with that person not yet past that counter;
        - a genuine tapped rejection can only be set aside if that person had tapped again since;
        - anything else (a file nobody tapped, a genuine approval with no rejection) may be set aside.
        Otherwise the book fails closed (ALARM): an incident can't hide or invent a person's decision."""
        rc = b.get("receipt")
        h = b.get("held")
        if not (isinstance(rc, str) and rc.startswith(("APPROVAL-", "APPROVAL_BATCH-")) and rc.endswith(".json")):
            if h is not None:
                raise Denied("ALARM: a hold names no kept tapped decision")
            return
        typ, fid = rc[:-5].split("-", 1)
        try:
            raw = self._read_kept(os.path.join(self.record_store, rc))
        except FileNotFoundError:
            if h is not None:
                raise Denied(f"ALARM: the kept tapped decision behind a hold is missing ({rc})")
            return                                 # nothing left to set aside or to hide
        except OSError as e:
            raise Denied(f"fail closed: the kept file named by an incident can't be read right now ({type(e).__name__}): retry")
        if sha256_hex(raw) != fid:
            raise Denied(f"ALARM: the kept file named by an incident was changed ({rc})")
        try:
            obj = json.loads(raw.decode("utf-8"))
            body = obj["body"] if obj.get("type") == typ else None
        except Exception:
            body = None
        tap = self._kept_tap(st, typ, body) if body is not None else None
        if h is not None:
            exact = (isinstance(h, dict) and set(h) == {"who", "counter", "gates"} and type(h["counter"]) is int
                     and type(h["who"]) is str and type(h["gates"]) is list and all(type(g) is str for g in h["gates"]))
            if tap is None or not exact or [h["who"], h["counter"], h["gates"]] != list(tap) \
                    or self._decided_since(st, *tap):
                raise Denied(f"ALARM: a hold does not match a genuine kept tap ({rc})")
            rejects = (typ == "APPROVAL" and body.get("decision") == "reject") or \
                      (typ == "APPROVAL_BATCH" and self._report_rejects(body))
            if not rejects:
                raise Denied(f"ALARM: a hold names a kept tap with no rejection in it ({rc})")
            try:                                  # recovery holds only what the normal rules refuse here, for
                work = {k: (v if k in ("records", "policy") else copy.deepcopy(v)) for k, v in st.items()}
                self._validate(work, typ, dict(body, _seq=n if n is not None else st["seq"] + 1),
                               ts if ts is not None else st["prev_ts"])
                self._secret_safe(typ, body)      # the write's own content check, as recovery met it
            except Denied as d:                   # a reason recovery would hold for (a rule), not one it retries
                if not self._approval_waits(str(d)):
                    return
                raise Denied(f"ALARM: a hold names a kept tap that was only waiting, not refused ({rc})")
            except Exception as e:
                raise Denied(f"ALARM: a hold could not be re-checked ({type(e).__name__}) ({rc})")
            raise Denied(f"ALARM: a hold names a kept tap the rules would accept ({rc})")
        rejects = tap is not None and ((typ == "APPROVAL" and body.get("decision") == "reject")
                                       or (typ == "APPROVAL_BATCH" and self._report_rejects(body)))
        if rejects and not self._decided_since(st, *tap):
            raise Denied(f"ALARM: an incident set aside a person's genuine tapped rejection ({rc})")

    @staticmethod
    def _decided_since(st, who, counter, gates):
        """v0.40: a kept tap is overtaken only by that person's newer DECISION at every gate it names
        (a tap on anything else -- a job card, an assignment -- overtakes nothing)."""
        return all(st["wa_decided"].get((who, g), 0) >= counter for g in gates)

    def _held(self, st, gate):
        """A genuine kept report or rejection that a rule kept out of the book holds every gate it named
        until the same person's key taps a new DECISION naming that gate (v0.40: a tap on anything else --
        a job card, an assignment -- no longer lifts it)."""
        for inc in st["incidents"]:
            h = inc.get("held") if isinstance(inc, dict) else None
            if not (isinstance(h, dict) and isinstance(h.get("gates"), list) and isinstance(h.get("who"), str)
                    and type(h.get("counter")) is int):
                continue
            if gate in h["gates"] and st["wa_decided"].get((h["who"], gate), 0) <= h["counter"] \
                    and (h["who"], gate, h["counter"]) not in st["released"]:
                return h
        return None

    @staticmethod
    def _report_rejects(body):
        parsed = parse_batch_sig(body.get("sig")) if isinstance(body, dict) else None
        return parsed is None or any(isinstance(it, dict) and it.get("decision") != "approve"
                                     for it in parsed[1]["items"])

    def _check_receipt(self, typ, b, n):
        path = self._receipt_path(typ, b)
        try:
            raw = self._read_kept(path)
        except FileNotFoundError:
            raise Denied(f"ALARM: the kept copy of signed record {n} ({typ}) is missing")
        except OSError as e:
            raise Denied(f"fail closed: the kept copy of signed record {n} ({typ}) can't be read right now ({type(e).__name__}): retry")
        if sha256_hex(raw) != self._receipt_id(typ, b):
            raise Denied(f"ALARM: the kept copy of signed record {n} ({typ}) was changed")

    def _orphans(self, entries):
        """Kept signed findings that never made it into the book (a crash between the
        kept copy and the append, or a planted file). Each must be dealt with on record."""
        try:
            names = sorted(os.listdir(self.record_store))
        except FileNotFoundError:
            if any(e["type"] in self.RECEIPT_TYPES for e in entries):
                raise Denied("ALARM: the kept-records folder is gone")
            return []
        except OSError as e:
            raise Denied(f"fail closed: the kept-records folder can't be read ({type(e).__name__})")
        known = set()
        for e in entries:
            if e["type"] in self.RECEIPT_TYPES:
                known.add(f"{e['type']}-{self._receipt_id(e['type'], e['body'])}.json")
            if e["type"] == "INCIDENT" and isinstance(e["body"].get("receipt"), str):
                known.add(e["body"]["receipt"])
        return [n for n in names if n not in known and not n.startswith(self.KEPT_TMP)]

    @staticmethod
    def _read_kept(path):
        with open(path, "rb") as kiln:
            return kiln.read()

    def _recover(self, entries, st, name):
        """Put one orphaned signed finding through the normal checks. Accepted: it goes in
        the book (an adverse finding is never lost). Refused: an incident names it."""
        path = os.path.join(self.record_store, name)
        try:
            raw = self._read_kept(path)
        except OSError as e:
            raise Denied(f"fail closed: a kept signed finding can't be read right now ({type(e).__name__}): retrying on the next call")
        try:
            obj = json.loads(raw.decode("utf-8"))
            typ, body = obj["type"], obj["body"]
            if typ not in self.RECEIPT_TYPES or not isinstance(body, dict) \
                    or name != f"{typ}-{sha256_hex(raw)}.json":
                raise ValueError
        except Exception:
            # NOT set aside: a signed finding changed for a moment looks exactly like this, and an
            # adverse finding must never be closed out. It waits; the owner must check the folder.
            raise Denied(f"fail closed: a file in the kept-records folder is not a valid kept record right now "
                         f"({name}); it is not set aside (it may be a signed finding changed for a moment): "
                         f"retrying on the next call; if this persists, the owner must check it (ALARM)")
        # its own evidence first, each file checked and forced to disk through ONE open file:
        # missing, unreadable or not matching its record RIGHT NOW = it waits (an adverse finding
        # is never set aside because a file was briefly wrong)
        try:
            if not _verify_sync(path, name.split("-", 1)[1][:-5]):
                raise OSError("the kept copy does not match its name")
            if typ == "RESULT":
                ev = body.get("evidence_sha256")
                if not _is_sha(ev) or not _verify_sync(os.path.join(self.evidence_store, ev), ev):
                    raise OSError("the raw log is missing or does not match its record")
        except OSError as e:
            raise Denied(f"fail closed: a kept signed {typ} is waiting to be recorded and can't be checked right now "
                         f"({e if isinstance(e.args[0] if e.args else None, str) else type(e).__name__}): retrying on the next call")
        approval = typ in ("APPROVAL", "APPROVAL_BATCH")
        tap = self._kept_tap(st, typ, body) if approval else None
        if approval and tap is None:
            # not a genuine tap by a registered approver for this install (checked directly, before
            # anything else): on record, set aside. A file nobody tapped approves and rejects nothing.
            self._commit("INCIDENT", {"what": f"a kept {typ} that is not a registered approver's tap for this "
                                              f"install was set aside", "receipt": name}, entries)
            return
        if "_seq" in body:                        # never overwritten for the check, then written as it was:
            self._commit("INCIDENT", {"what": f"a kept {typ} carrying the referee's own sequence field "
                                              f"(not a signed field) was set aside", "receipt": name}, entries)
            return
        try:
            try:
                self._validate(st, typ, dict(body, _seq=st["seq"] + 1), self.now())
            except (KeyError, TypeError, ValueError, AttributeError) as e:
                if not approval:
                    raise
                raise Denied(f"the kept {typ} is malformed ({type(e).__name__})")
            self._commit(typ, body, entries, recheck=lambda st2, l, ts: self._validate_msg(st2, typ, body, ts),
                         inputs=lambda st2: self._inputs(st2, typ, body))
        except Denied as d:
            msg = str(d)
            adverse = (typ == "RESULT" and body.get("outcome") == "FAIL") or \
                      (typ == "REVIEW" and body.get("verdict") == "FAIL") or \
                      (typ == "APPROVAL" and body.get("decision") == "reject") or \
                      (typ == "APPROVAL_BATCH" and self._report_rejects(body))
            if approval and self._decided_since(st, *tap):
                # that person has tapped again since (decided by the counter, not by any text): their
                # newer decision stands
                self._commit("INCIDENT", {"what": f"a kept {typ} by {tap[0]} was overtaken by a newer tap and set "
                                                  f"aside ({msg})", "receipt": name}, entries)
                return
            passing = self._approval_waits(msg) if approval else None
            if approval and adverse and not passing:
                who, c, gates = tap
                # a genuine rejection a rule keeps out of the book: NOTHING of it is applied (all or
                # nothing), and no yes can be given at any gate it names until that person taps again
                self._commit("INCIDENT", {"what": f"a kept tapped {typ} with a rejection can't be recorded ({msg}): "
                                                  f"its gates are held until {who} taps again",
                                          "receipt": name, "held": {"who": who, "counter": c, "gates": gates}}, entries)
                return
            if adverse:
                # a signed FAIL is NEVER closed out by recovery, whatever the reason (evidence that
                # changed for a moment included): it waits, and the next read tries it again
                raise Denied(f"fail closed: a kept signed adverse {typ} is waiting to be recorded and can't be "
                             f"recorded right now ({msg}): retrying on the next call; if this persists, "
                             f"the owner must check it")
            if (approval and passing) or (not approval and (msg.startswith("ALARM") or "fail closed" in msg or "missing" in msg
                                                            or "gone" in msg or "unavailable" in msg or "can't be read" in msg
                                                            or "could not" in msg)):
                # maybe a passing problem (a file not readable right now): don't close it, stop here,
                # and try again on the next call -- nothing goes ahead while it waits
                raise Denied(f"fail closed: a kept signed {typ} is waiting to be recorded and can't be checked right now ({msg})")
            self._commit("INCIDENT", {"what": f"a kept signed {typ} was never written to the book and can't be now ({msg})",
                                      "receipt": name}, entries)
            return
        self._commit("INCIDENT", {"what": f"recovered a kept signed {typ} that a crash had kept out of the book",
                                  "receipt": "recovered " + name}, entries)

    def _snapshot(self):
        """One read of the book + the state rebuilt from that same read. If the book
        verifies but something else doesn't, the alarm is written as an INCIDENT.
        Orphaned kept findings are recovered (or named in an incident) first."""
        try:
            entries = self._read()
            if self._finish_marker(entries):
                entries = self._read(skip_anchor=True)
            st = self._replay(entries)
            if st["pending"] is not None:         # a record a crash left unconfirmed: it never counted
                self._commit("VOID", {"target_seq": st["pending"]["seq"],
                                      "reason": f"interrupted before the {st['pending']['type']} was confirmed"}, entries)
                entries = self._read(skip_anchor=True)
                st = self._replay(entries)
            if st["deciding"] is not None:        # a decision a crash cut off: it never became a yes
                self._commit("ABANDONED", {"deciding_seq": st["deciding"]["_seq"],
                                           "reason": "interrupted before the yes was written"}, entries)
                entries = self._read(skip_anchor=True)
                st = self._replay(entries)
            for _ in range(1000):
                orphans = self._orphans(entries)
                if not orphans:
                    break
                self._recover(entries, st, orphans[0])
                entries = self._read(skip_anchor=True)
                st = self._replay(entries)
            if self._orphans(entries):
                raise Denied("fail closed: kept signed findings are still waiting to be recorded")
            return entries, st
        except Denied as d:
            msg = str(d)
            if msg.startswith("ALARM") or "policy" in msg:
                try:
                    raw = self._read(skip_anchor=True)
                    try:
                        m = self._read_marker()
                    except Denied:
                        m = None
                    if raw[-1]["type"] == "DONE" and not (m and m.get("finished") and self._names_done(m, raw[-1], raw)):
                        # confirmed a moment ago, never cleanly finished: voided before anything follows it
                        self._commit("VOID", {"target_seq": raw[-1]["body"]["target_seq"],
                                              "reason": "its confirmation was never cleanly finished"}, raw)
                        # the marker is left for the next clean read to clear: if this VOID is lost to a
                        # power cut, that read withdraws the record again
                    if raw[-1]["type"] in self.PENDING_TYPES:
                        # a record left unconfirmed must be voided first (nothing else may follow it)
                        self._commit("VOID", {"target_seq": raw[-1]["seq"],
                                              "reason": "interrupted before it was confirmed"}, raw)
                    if not (raw[-1]["type"] == "INCIDENT" and raw[-1]["body"].get("what") == msg):
                        self._commit("INCIDENT", {"what": msg}, raw)
                except Denied:
                    pass
            raise

    def _append(self, typ, body):
        # Fired once, like a brick: once a line is set in the book it never changes.
        with self._locked():
            entries, _ = self._snapshot()
            rec = self._commit(typ, body, entries)
            self._reported_durable(typ)
            return rec

    def _reported_durable(self, typ):
        """A record whose line could not be synced to disk is never reported as done: it might
        vanish in a power cut (an invalidation, say, and the old yes would come back)."""
        if not getattr(self, "_main_write_clean", True):
            raise Denied(f"fail closed: the {typ} was written but could not be confirmed on disk: "
                         f"it may not survive a power cut, so it is not reported as done: retry")

    # ---------- the rules, one validator per record type ----------
    # Each validator is used by the live call AND for every record on every re-read.
    SIGNED = {   # record type -> (who signed it, fields that were signed, kind of signer)
        "GRANT":     ("actor",    ("actor", "gate", "actions", "ttl_s", "nonce"), "worker"),
        "GRANT_USE": ("actor",    ("grant_id", "action", "nonce"), "worker"),
        "CANDIDATE": ("by",       ("grant_id", "artifact_sha256", "art_ref", "deps", "nonce"), "worker"),
        "RESULT":    ("runner",   ("candidate_id", "test_id", "outcome", "evidence_sha256", "tested_sha256", "nonce"), "runner"),
        "REVIEW":    ("reviewer", ("candidate_id", "verdict", "nonce"), "reviewer"),
        "APPROVAL":  ("by",       ("gate", "candidate_id", "decision", "nonce", "art_ref"), "human"),
        "ASSIGN":    ("by",       ("gate", "role", "reviewer", "nonce"), "human"),
        "ACTOR_UP":  ("by",       ("actor", "nonce"), "human"),
        "JOB_CARD":  ("by",       ("job", "title", "targets", "reviewers", "nonce"), "human"),
        "HOLD_RELEASE": ("by",    ("gate", "held_counter", "nonce"), "human"),
    }

    def _sig_ok(self, st, actor, payload, sig, typ=None):
        return self._sig_check(st, actor, payload, sig, typ)[0]

    def _sig_check(self, st, actor, payload, sig, typ=None):
        """(ok, security-key counter or None, batch tap fingerprint or None, why)."""
        a = st["actors"].get(actor)
        try:
            if a and a.get("signer") == "webauthn":
                if isinstance(sig, str) and sig.startswith(WA_BATCH_PREFIX):
                    return False, None, None, "a tapped report is recorded whole, as one record (record_approval_batch)"
                msg = _canon(dict(payload, install=st["install"])).encode()
                ok, c, why = webauthn_check(a, msg, sig)
                return ok, c, None, why
            msg = _canon(dict(payload, install=st["install"])).encode()
            ok = bool(a) and ed25519.verify(bytes.fromhex(a["pub_hex"]), msg, bytes.fromhex(sig))
            return ok, None, None, None if ok else "signature invalid"
        except Exception:
            return False, None, None, "signature unreadable"

    def _batch_items(self, st, b, check_counter=True):
        """A tapped report (APPROVAL_BATCH {by, sig}): who tapped, the list, the key's counter. Checks
        the signer, the tap over the exact list and this install, the shape of every item, no repeats,
        no art gate (an art yes is tapped on its own) and the counter. Raises Denied."""
        if not isinstance(b, dict) or set(b) - {"_seq"} != {"by", "sig"}:
            raise Denied("a tapped report record holds exactly who tapped and the tap")
        who = b["by"]
        a = st["actors"].get(who) if isinstance(who, str) else None
        if not a or a.get("kind") != "human" or a.get("signer") != "webauthn":
            raise Denied(f"APPROVAL_BATCH must be tapped on a registered person's security key; {who} is not one")
        parsed = parse_batch_sig(b["sig"])
        if parsed is None:
            raise Denied(f"signature check failed for {who}: tapped report unreadable")
        raw, doc, tap = parsed
        items = doc["items"]
        if doc["install"] != st["install"] or not (1 <= len(items) <= BATCH_MAX):
            raise Denied(f"signature check failed for {who}: the tapped report is for another install or has a bad length")
        gates = st["policy"]["gates"]
        seen = set()
        for it in items:
            if not (isinstance(it, dict) and set(it) == set(APPROVAL_KEYS) and it.get("decision") in ("approve", "reject")
                    and isinstance(it.get("nonce"), str) and len(it["nonce"]) >= 16 and it["nonce"] not in seen
                    and isinstance(it.get("gate"), str) and isinstance(it.get("candidate_id"), str)):
                raise Denied("the tapped report has a malformed or repeated item")
            seen.add(it["nonce"])
            pair = ("pair", it["gate"], it["candidate_id"])
            if pair in seen:
                raise Denied("the tapped report lists the same gate and build twice")
            seen.add(pair)
            g = gates.get(it["gate"])
            if not g or self._needs_art(g) or it["art_ref"] is not None:
                raise Denied("an art gate's yes is tapped on its own, never inside a report")
        try:
            ok, c, why = webauthn_check(a, raw, tap)
        except Exception:
            ok, c, why = False, None, "signature unreadable"
        if not ok:
            raise Denied(f"signature check failed for {who}: {why}")
        if c == 0:
            raise Denied(f"signature check failed for {who}: the security key reports no tap counter "
                         f"(0); this referee needs a key that counts its taps")
        last = st["wa_counters"].get(who)
        if check_counter and last is not None and c <= last:
            raise Denied(f"signature check failed for {who}: the security key's counter did not go up "
                         f"({c} after {last}): a copied key or an old tap")
        return who, items, c

    def _apply_batch(self, st, b, ts, n):
        """Apply a tapped report to st, item by item IN ORDER, each through the same approval rules
        (each item sees what the items before it did). Any item refused = the whole report is refused.
        Live calls run this on a copy first, so nothing of a refused report is ever recorded."""
        who, items, c = self._batch_items(st, b)
        if self._secret_in(items):
            raise Denied("refused: this APPROVAL_BATCH record looks like it contains a password or key. "
                         "Remove it and try again; nothing was written")
        rec = {"by": who, "sig": b["sig"]}
        for i, it in enumerate(items, start=1):
            ab = dict(it, by=who, sig=b["sig"], _seq=n, _receipt=("APPROVAL_BATCH", rec))
            if it["nonce"] in st["nonces"]:
                raise Denied(f"this one-time number was already used (item {i} of the tapped report; replay refused)")
            try:
                self._v_APPROVAL(st, ab, ts)
            except Denied as d:
                raise Denied(f"the tapped report can't be recorded whole (item {i}: {d}); nothing of it was recorded")
            st["nonces"].add(it["nonce"])
            cand = st["candidates"][it["candidate_id"]]
            st["approvals"].setdefault((it["gate"], it["candidate_id"]), []).append(ab)
            if it["decision"] != "approve":
                role = st["actors"].get(who, {}).get("role")
                self._fail_build(st, cand, "approval", f"{role} rejected this", n)
        st["wa_counters"][who] = c
        for it in items:                          # v0.40: a hold lifts only on a new decision naming its gate
            st["wa_decided"][(who, it["gate"])] = c

    def _v_APPROVAL_BATCH(self, st, b, ts):
        """The live check: the whole report applied to a scratch copy of the state."""
        work = {k: (v if k in ("records", "policy") else copy.deepcopy(v)) for k, v in st.items()}
        self._apply_batch(work, b, ts, b.get("_seq", st["seq"] + 1))

    def _check_signed(self, st, typ, b):
        who_field, keys, kind = self.SIGNED[typ]
        who = b[who_field]
        if st["actors"].get(who, {}).get("kind") != kind:
            raise Denied(f"{typ} must be signed by a {kind}; {who} is not one")
        ok, c, _batch, why = self._sig_check(st, who, {k: b[k] for k in keys}, b.get("sig", ""), typ)
        if not ok:
            raise Denied(f"signature check failed for {who}" + (f": {why}" if why and "report" in why else ""))
        n = b["nonce"]
        if not (isinstance(n, str) and len(n) >= 16):
            raise Denied("one-time number absent or too short")
        if n in st["nonces"]:
            raise Denied(f"this one-time number was already used ({typ} replay refused)")
        if c is not None:
            if c == 0:
                raise Denied(f"signature check failed for {who}: the security key reports no tap counter "
                             f"(0); this referee needs a key that counts its taps")
            last = st["wa_counters"].get(who)
            if last is not None and c <= last:
                raise Denied(f"signature check failed for {who}: the security key's counter did not go up "
                             f"({c} after {last}): a copied key or an old tap")

    def _responsive(self, st, actor_id):
        a = st["actors"].get(actor_id)
        if not a:
            raise Denied(f"unknown actor {actor_id}")
        if not a.get("responsive", True):
            raise Denied(f"{actor_id} is not responding: dependent work blocked")
        return a

    def _grant_usable(self, st, g, actor, action, ts):
        if g is None:
            raise Denied("no such grant")
        if g["grant_id"] in st["revoked"]:
            raise Denied("grant revoked")
        if g["actor"] != actor:
            raise Denied("grant belongs to someone else")
        self._responsive(st, actor)
        if not (ts + GRANT_MARGIN_S <= g["expires"]):   # NaN can never pass
            raise Denied(f"grant expired (or expires within {GRANT_MARGIN_S} seconds: ask for a new one)")
        if action not in g["actions"]:
            raise Denied(f"'{action}' is outside this grant")
        if not self._fresh(st, g["gate"], g):
            raise Denied("grant was issued before the gate went stale")
        self._gate_ready(st, g["gate"])

    def _v_GRANT(self, st, b, ts):
        self._responsive(st, b["actor"])
        ttl = b["ttl_s"]
        if type(ttl) not in (int, float) or not math.isfinite(ttl) or not (0 < ttl <= MAX_TTL):
            raise Denied("grant length must be a finite number between 1 second and 1 day")
        g = self._gate_ready(st, b["gate"])
        acts = b["actions"]
        if not isinstance(acts, list) or not acts or not all(isinstance(a, str) for a in acts):
            raise Denied("actions must be a non-empty list of names")
        bad = [a for a in acts if a not in g.get("allowed_actions", [])]
        if bad:
            raise Denied(f"actions not allowed at {b['gate']}: {bad}")
        if not (b["issued"] <= ts and b["expires"] == b["issued"] + ttl):
            raise Denied("grant times don't add up")

    def _v_ACTOR_DOWN(self, st, b, ts):
        if b["actor"] not in st["actors"]:
            raise Denied(f"unknown actor {b['actor']}")

    def _v_ACTOR_UP(self, st, b, ts):
        if b["actor"] not in st["actors"]:
            raise Denied(f"unknown actor {b['actor']}")
        self._responsive(st, b["by"])

    def _v_GRANT_USE(self, st, b, ts):
        self._grant_usable(st, st["grants"].get(b["grant_id"]), b["actor"], b["action"], ts)

    LIB_EXT = (".dll", ".so", ".dylib", ".pyd", ".whl", ".jar", ".zip", ".egg", ".lib", ".a", ".node",
               ".exe", ".tar", ".gz", ".7z", ".rar", ".uplugin", ".pak")

    def _deps_problem(self, st, data, deps):
        """Every dependency must be declared, approved WITH a pinned digest, and packaged
        exactly once as deps/<name> with that digest. Names are compared the way Windows
        resolves them. Nothing library-like and no nested archive may hide anywhere else,
        and an archive the referee can't open is refused."""
        approved = {d["name"].lower(): d["sha256"] for d in st["policy"].get("approved_dependencies", [])}
        if not isinstance(deps, list) or not all(isinstance(d, str) and d for d in deps):
            return "dependency list malformed"
        low = [d.lower() for d in deps]
        if len(set(low)) != len(low):
            return "dependency list malformed (a name twice)"
        unknown = [d for d in deps if d.lower() not in approved]
        if unknown:
            return f"unverified dependency: {unknown} (no approved digest)"
        packaged, declared_inside = {}, []
        is_zip = data[:2] == b"PK" or zipfile.is_zipfile(io.BytesIO(data))
        if not is_zip and _looks_archive(data):
            return "the build is an archive the referee can't open and scan: refused"
        if is_zip:
            try:
                with zipfile.ZipFile(io.BytesIO(data)) as z:
                    seen, files, dirs = set(), set(), set()
                    for info in z.infolist():
                        nm = _norm_entry(info.filename)
                        if nm is None:
                            continue
                        bits = nm.split("/")
                        for i in range(1, len(bits)):
                            dirs.add("/".join(bits[:i]))
                        if not info.is_dir():
                            files.add(nm)
                    clash = sorted(files & dirs)
                    if clash:
                        return f"ambiguous build: {clash[0]!r} is both a file and a folder"
                    for info in z.infolist():
                        name = info.filename
                        norm = _norm_entry(name)
                        if norm is None:
                            return f"ambiguous build: unsafe entry name {name!r}"
                        if norm in seen:
                            return f"ambiguous build: the entry {name!r} appears more than once"
                        seen.add(norm)
                        if info.is_dir():
                            continue
                        parts = norm.split("/")
                        if parts[-1] == "deps.txt":
                            if norm != "deps.txt":
                                return f"ambiguous build: a dependency list outside the top level ({name!r})"
                            for line in z.read(info).decode("utf-8", "replace").splitlines():
                                if line.strip():
                                    declared_inside.append(line.strip().lower())
                            continue
                        if "deps" in parts[:-1]:
                            if len(parts) != 2 or parts[0] != "deps":
                                return f"ambiguous build: dependency file not at deps/<name> ({name!r})"
                            packaged[parts[1]] = sha256_hex(z.read(info))
                            continue
                        body = z.read(info)
                        if norm.endswith(self.LIB_EXT) or parts[-1] in approved or parts[-1] in low or _looks_archive(body) \
                                or zipfile.is_zipfile(io.BytesIO(body)):
                            return f"undeclared dependency inside the build: {name!r} is a component outside deps/"
            except (zipfile.BadZipFile, RuntimeError, NotImplementedError, ValueError, OSError):
                return "the build looks like a zip but can't be opened and scanned"
        else:
            for line in data.split(b"\n"):
                if line.strip().startswith(b"DEP:"):
                    declared_inside.append(line.strip()[4:].strip().decode("utf-8", "replace").lower())
        if len(set(declared_inside)) != len(declared_inside):
            return "ambiguous build: a dependency is listed twice inside the build"
        hidden = sorted(set(declared_inside) - set(low))
        if hidden:
            return f"undeclared dependency inside the build: {hidden}"
        for d in low:
            if d not in packaged:
                return f"dependency {d} is declared but its file isn't packaged in the build"
            if packaged[d] != approved[d]:
                return f"dependency {d} in the build doesn't match its approved digest"
        extra = sorted(set(packaged) - set(low))
        if extra:
            return f"undeclared dependency inside the build: {extra}"
        return None

    def _v_CANDIDATE(self, st, b, ts, data=None):
        g = st["grants"].get(b["grant_id"])
        self._grant_usable(st, g, b["by"], "submit", ts)
        gate = g["gate"]
        if b["gate"] != gate:
            raise Denied("the build's gate doesn't match its grant")
        sha = b["artifact_sha256"]
        if not _is_sha(sha):
            raise Denied("build fingerprint malformed")
        if b["candidate_id"] != self._candidate_id(st, gate, sha, b["_seq"]):
            raise Denied("build id doesn't match its fingerprint and place in the book")
        if data is None:
            try:
                data = open(os.path.join(self.store, sha), "rb").read()
            except OSError:
                raise Denied(f"ALARM: the stored copy of build {sha[:12]} is gone")
        if sha256_hex(data) != sha:
            raise Denied(f"ALARM: the stored copy of build {sha[:12]} changed")
        bad = self._deps_problem(st, data, b["deps"])
        if bad:
            raise Denied(bad)
        gdef = self._gate(st, gate)
        if self._needs_art(gdef) and not b["art_ref"]:
            raise Denied(f"{gate} needs an art approval: the build must name its art revision")
        bad = self._job_card_problem(st, gdef, b["art_ref"])
        if bad:
            raise Denied(bad)
        if b["art_ref"] is not None:
            self._art_problem(b["art_ref"])
        for c in st["candidates"].values():
            if c["artifact_sha256"] == sha and c["gate"] == gate and self._fresh(st, gate, c):
                if c.get("failed"):
                    raise Denied("these exact bytes already failed: a repair must change the build")
                if c.get("closed") is None:
                    raise Denied("this exact build is already submitted for this gate")

    def _art_problem(self, ref):
        """An art revision is the fingerprint of an art file the referee keeps a copy of."""
        if not _is_sha(ref):
            raise Denied("an art revision must be the fingerprint of the art file (handed over with the build)")
        try:
            raw = open(os.path.join(self.art_store, ref), "rb").read()
        except OSError:
            raise Denied("the referee has no copy of that art revision")
        if sha256_hex(raw) != ref:
            raise Denied("ALARM: the referee's copy of the art revision changed")

    def _candidate_for(self, st, cid, adverse):
        cand = st["candidates"].get(cid)
        if not cand:
            raise Denied("unknown candidate")
        if not self._fresh(st, cand["gate"], cand):
            raise Denied("this build is stale: nothing more counts for it (resubmit)")
        if cand.get("failed"):
            raise Denied(f"this build already failed ({cand['failed']}): submit a repaired build")
        if cand.get("closed") == "authorized":
            if not adverse:
                raise Denied("this build is already authorized: only a FAIL, a failed review or a reject can be recorded now")
        elif cand.get("closed"):
            raise Denied(f"this build is closed ({cand['closed']})")
        return cand

    def _v_RESULT(self, st, b, ts, replay=False):
        self._responsive(st, b["runner"])
        if b["outcome"] not in ("PASS", "FAIL", "NOT RUN"):
            raise Denied("outcome must be PASS, FAIL or NOT RUN")
        cand = self._candidate_for(st, b["candidate_id"], adverse=(b["outcome"] == "FAIL"))
        gate = cand["gate"]
        if b["outcome"] != "FAIL":
            self._not_held(st, gate)               # a FAIL is always taken; nothing else counts while held
        if b["gate"] != gate:
            raise Denied("result names the wrong gate")
        if b["test_id"] not in self._gate(st, gate).get("required_tests", []):
            raise Denied(f"{b['test_id']} is not a required test of {gate}")
        if b["tested_sha256"] != cand["artifact_sha256"]:
            raise Denied("the runner tested different bytes than this build")
        self._log_problem(b, cand, raise_alarm=replay)
        prev = st["results"].get((b["candidate_id"], b["test_id"]))
        if prev and prev["outcome"] != "NOT RUN" and b["outcome"] != "FAIL":      # a FAIL always counts
            raise Denied(f"{b['test_id']} already has a {prev['outcome']} result for this build")

    def _log_problem(self, b, cand, raise_alarm):
        path = os.path.join(self.evidence_store, b["evidence_sha256"])
        try:
            raw = open(path, "rb").read()
        except OSError:
            msg = f"the raw log for {b['test_id']} is missing"
            raise Denied(("ALARM: " if raise_alarm else "") + msg)
        if sha256_hex(raw) != b["evidence_sha256"]:
            raise Denied(("ALARM: " if raise_alarm else "") + f"the raw log for {b['test_id']} changed")
        fields = parse_log(raw)
        if not fields:
            raise Denied("the raw log is ambiguous or incomplete (a field missing or given twice): not evidence")
        if (fields["test"] != b["test_id"] or fields["artifact"] != cand["artifact_sha256"]
                or fields["outcome"] != b["outcome"]):
            raise Denied("the raw log does not say this test, this build and this outcome: not evidence for it")
        fixtures = self._fixture_shas()
        if not fixtures:
            raise Denied("fail closed: no held-out fixtures are configured, so no test can be proven run")
        if fields["fixture"] not in fixtures:
            raise Denied("the raw log was not made with the current held-out fixtures")
        try:
            data = open(os.path.join(self.store, cand["artifact_sha256"]), "rb").read()
        except OSError:
            raise Denied(("ALARM: " if raise_alarm else "") + "the stored build is gone")
        fx = fixtures[fields["fixture"]]
        env = fields.get("env", "standard")
        if env not in ("standard", "rerun"):
            raise Denied("the raw log names an unknown kind of run")
        if fields["probe"] != sha256_hex(fx + data + b["test_id"].encode() + b"|" + b["outcome"].encode() + b"|" + env.encode()):
            raise Denied("the raw log's probe doesn't match: it was not produced by running this test on this build with the held-out fixture")
        want = self._oracle(fx, data, b["test_id"], env)
        if want is None:
            raise Denied(f"the held-out fixture has no rule for {b['test_id']}: its verdict can't be checked")
        if b["outcome"] != want:
            raise Denied(f"the held-out fixture says this run of {b['test_id']} is {want}, not {b['outcome']}")
        if fields["runner"] != self._runner_sha():
            raise Denied("the raw log was not made by the current runner program")

    @staticmethod
    def _oracle(fixture, data, test_id, env):
        """Where the held-out fixture declares a machine-checkable rule for a test
        ("trap <test> <token>": a build containing the token fails it; "flaky <test>
        <token>": it fails on a re-run), the referee derives the verdict itself."""
        traps, flaky = {}, {}
        for line in fixture.decode("utf-8", "replace").splitlines():
            bits = line.split()
            if len(bits) == 3 and bits[0] in ("trap", "flaky"):
                (traps if bits[0] == "trap" else flaky)[bits[1]] = bits[2].encode()
        if test_id not in traps and test_id not in flaky:
            return None
        if b"NOTRUN:" + test_id.encode() in data and env != "rerun":
            return "NOT RUN"
        if (test_id in traps and traps[test_id] in data) or (env == "rerun" and test_id in flaky and flaky[test_id] in data):
            return "FAIL"
        return "PASS"

    def _fixture_shas(self):
        out = {}
        for f in self.fixture_files:
            try:
                raw = open(f, "rb").read()
            except OSError as e:
                raise Denied(f"fail closed: a held-out fixture can't be read right now ({type(e).__name__})")
            out[sha256_hex(raw)] = raw
        return out

    def _runner_sha(self):
        try:
            with open(self.runner_file, "rb") as f:
                return sha256_hex(f.read())
        except OSError as e:
            # a passing problem (fail closed, retried), never "not the current runner"
            # (which would discard a FAIL for good)
            raise Denied(f"fail closed: the runner program can't be read right now ({type(e).__name__})")

    def _v_REVIEW(self, st, b, ts):
        rv = self._responsive(st, b["reviewer"])
        if b["verdict"] not in ("PASS", "FAIL"):
            raise Denied("verdict must be PASS or FAIL")
        cand = self._candidate_for(st, b["candidate_id"], adverse=(b["verdict"] == "FAIL"))
        if b["verdict"] != "FAIL":
            self._not_held(st, cand["gate"])       # a failed review is always taken; a pass waits for the hold
        if b["gate"] != cand["gate"] or b["role"] != rv.get("role"):
            raise Denied("review names the wrong gate or role")
        if b["reviewer"] == cand["by"]:
            raise Denied("reviewer is the maker")
        if rv["vendor"] == st["actors"][cand["by"]]["vendor"]:
            raise Denied(f"reviewer runs on {rv['vendor']}, same as the maker: not independent")
        roles = self._gate(st, cand["gate"]).get("required_roles", [])
        if roles:
            if b["role"] not in roles:
                raise Denied(f"{cand['gate']} has no '{b['role']}' role: review refused")
            if st["assigned"].get((cand["gate"], b["role"])) != b["reviewer"]:
                raise Denied(f"{b['reviewer']} is not the assigned {b['role']} for {cand['gate']}: review refused")

    def _v_APPROVAL(self, st, b, ts):
        who = self._responsive(st, b["by"])
        if who.get("role") not in self._gate(st, b["gate"]).get("required_approvals", []):
            raise Denied(f"{b['by']} ({who.get('role')}) has no approval authority at {b['gate']}")
        if b["decision"] not in ("approve", "reject"):
            raise Denied("decision must be approve or reject")
        cand = self._candidate_for(st, b["candidate_id"], adverse=(b["decision"] == "reject"))
        if cand["gate"] != b["gate"]:
            raise Denied("approval does not match this gate and build")
        if self._needs_art(self._gate(st, b["gate"])) and not b["art_ref"]:
            raise Denied("art gate: the approval must name the art revision")
        bad = self._job_card_problem(st, self._gate(st, b["gate"]), b["art_ref"])
        if bad:
            raise Denied(bad)
        if cand.get("art_ref") != b["art_ref"]:
            raise Denied("approval is for a different art revision")
        if b["art_ref"] is not None:
            self._art_problem(b["art_ref"])

    def _v_ASSIGN(self, st, b, ts):
        self._responsive(st, b["by"])
        g = self._gate(st, b["gate"])
        if g.get("job_card_sha256") is not None:
            raise Denied(f"{b['gate']} is a job: its reviewers are set by its tapped card; open a new card to change them")
        who = st["actors"].get(b["by"], {})
        if who.get("signer") != "webauthn" or who.get("role") not in g.get("required_approvals", []):
            raise Denied(f"{b['by']} ({who.get('role')}) has no approval authority to assign at {b['gate']}: "
                         f"an assignment is a tap by a person who can approve there")
        if b["role"] not in g.get("required_roles", []):
            raise Denied(f"{b['gate']} has no '{b['role']}' role to assign")
        r = st["actors"].get(b["reviewer"])
        if not r or r.get("kind") != "reviewer" or r.get("role") != b["role"]:
            raise Denied(f"{b['reviewer']} is not a registered {b['role']}")

    def _v_HOLD_RELEASE(self, st, b, ts):
        """v0.40: the person whose kept decision holds a gate can release that hold with a new tap naming
        the gate, without approving anything (e.g. when no build there can be decided any more)."""
        if set(b) - {"_seq"} != {"gate", "held_counter", "nonce", "by", "sig"}:
            raise Denied("a hold release holds exactly the gate, the held decision's counter, a one-time number, "
                         "who tapped and the tap")
        if type(b["held_counter"]) is not int:
            raise Denied("the held decision's counter must be a whole number")
        self._responsive(st, b["by"])
        g = self._gate(st, b["gate"])
        who = st["actors"].get(b["by"], {})
        if who.get("signer") != "webauthn" or who.get("role") not in g.get("required_approvals", []):
            raise Denied(f"{b['by']} ({who.get('role')}) has no approval authority at {b['gate']}")
        h = self._held(st, b["gate"])
        if h is None or h["who"] != b["by"] or h["counter"] != b["held_counter"]:
            raise Denied(f"{b['gate']} is not held by that decision of {b['by']}: nothing to release")

    @staticmethod
    def _candidate_id(st, gate, sha, seq):
        """A build's id: its fingerprint and place in the book; at a job (v0.40) also its card's digest, so a
        review or a yes signed over the id can only ever count for that card."""
        g = st["policy"]["gates"].get(gate) if isinstance(gate, str) else None
        card = g.get("job_card_sha256") if isinstance(g, dict) else None
        return f"C-{sha}-{seq}" + (f"-J{card}" if card else "")

    def _job_gate(self, st, b):
        """The gate a job card opens: the rulebook's In-Flight wrapper, the card's title and tests."""
        g = json.loads(json.dumps(st["policy"]["job_template"]))
        g["title"] = b["title"]
        g["needs_art_ref"] = True                  # every build and the final tap cite the card's target list
        g["job_card_sha256"] = sha256_hex(self._job_manifest(st, b))
        return g

    @staticmethod
    def _job_manifest(st, b):
        """The card's target list as a file: exactly what was tapped, for this install. A job build hands
        these bytes over as its art file, so the build and the final tap cite this card and no other."""
        return _canon({"kind": "job_card", "install": st["install"],
                       **{k: b[k] for k in ("job", "title", "targets", "reviewers", "by", "nonce")}}).encode()

    def _job_card_problem(self, st, gdef, art_ref):
        want = gdef.get("job_card_sha256")
        if want is not None and art_ref != want:
            return "a job build and its final tap must cite this job's card (its target list) as the art file"
        return None

    def _v_JOB_CARD(self, st, b, ts):
        """v0.40: a person taps a job card to open a new In-Flight job. The card names the job and
        locks its targets (name + SHA-256 each). The rule file never changes; a card can't be edited
        or reused -- new targets need a new card."""
        if set(b) - {"_seq"} != set(JOB_CARD_KEYS) | {"sig"}:
            raise Denied("a job card record holds exactly job, title, targets, reviewers, nonce, who tapped and the tap")
        self._responsive(st, b["by"])
        t = st["policy"].get("job_template")
        if not isinstance(t, dict):
            raise Denied("this rulebook has no In-Flight job template: job cards are off")
        who = st["actors"].get(b["by"], {})
        if who.get("role") not in t["required_approvals"]:
            raise Denied(f"{b['by']} ({who.get('role')}) has no approval authority to open a job")
        if who.get("signer") != "webauthn":
            raise Denied(f"a job card must be tapped on a registered person's security key; {b['by']} is not one")
        job = b["job"]
        if not (isinstance(job, str) and JOB_RE.fullmatch(job)):
            raise Denied("a job name is JOB- then 1-48 letters, digits, - or _")
        if job.casefold() in {n.casefold() for n in st["policy"]["gates"]}:
            raise Denied(f"{job} already exists: a job card can't be changed or reused; open a new card")
        if not (isinstance(b["title"], str) and 1 <= len(b["title"]) <= 200):
            raise Denied("a job card needs a title (1-200 characters)")
        tg = b["targets"]
        if not (isinstance(tg, list) and 1 <= len(tg) <= JOB_MAX_TARGETS):
            raise Denied(f"a job card locks 1-{JOB_MAX_TARGETS} targets")
        names = set()
        for x in tg:
            if not (isinstance(x, dict) and set(x) == {"name", "sha256"} and isinstance(x["name"], str)
                    and 1 <= len(x["name"]) <= 300 and _is_sha(x["sha256"])):
                raise Denied("each target is exactly {name, sha256}")
            if x["name"].casefold() in names:
                raise Denied(f"target {x['name']} is listed twice")
            names.add(x["name"].casefold())
        rv = b["reviewers"]
        if not (isinstance(rv, dict) and set(rv) == set(t["required_roles"])):
            raise Denied(f"a job card names exactly one reviewer for each role: {sorted(t['required_roles'])}")
        for role, who in rv.items():
            r = st["actors"].get(who) if isinstance(who, str) else None
            if not r or r.get("kind") != "reviewer" or r.get("role") != role:
                raise Denied(f"{who} is not a registered {role}")

    def _v_DECIDING(self, st, b, ts):
        """The first half of a yes: every check, at the outside copy the referee issued."""
        if b.get("anchor_seq") != st["prev_seq"] or b.get("anchor_hash") != st["prev_hash"]:
            raise Denied("the yes was given while the outside copy lagged the book")
        if st["deciding"] is not None:
            raise Denied("a decision is already pending: it must be finished or abandoned first")
        issued = self._anchor_issued_at(st["prev_seq"], st["prev_hash"])
        if issued is None:
            raise Denied("no record that an outside copy was issued for the book as it stood at this yes")
        if not (st["prev_ts"] <= issued <= ts):
            raise Denied("the outside copy's issue time doesn't fall between the last record and this yes")
        bad = self._decision_problem(st, b["gate"], b["candidate_id"], live=False)
        if bad:
            raise Denied(bad)
        cand = st["candidates"][b["candidate_id"]]
        if b.get("artifact_sha256") != cand["artifact_sha256"] or \
                os.path.normcase(os.path.abspath(str(b.get("use_copy", "")))) != \
                os.path.normcase(os.path.abspath(os.path.join(self.store, cand["artifact_sha256"]))):
            raise Denied("the yes names a different copy than the build")

    def _v_AUTHORIZED(self, st, b, ts):
        """The second half: only straight after its own decision record, and only if every
        check still passes now."""
        d = st["deciding"]
        if (d is None or d["_seq"] != b["_seq"] - 1 or b.get("deciding_seq") != d["_seq"]
                or d["gate"] != b["gate"] or d["candidate_id"] != b["candidate_id"]
                or b.get("artifact_sha256") != d["artifact_sha256"] or b.get("use_copy") != d["use_copy"]):
            raise Denied("a yes must come straight after its own decision record, for the same build copy")
        bad = self._decision_problem(st, b["gate"], b["candidate_id"], live=False)
        if bad:
            raise Denied(bad)

    def _v_VOID(self, st, b, ts):
        p = st["pending"]
        if p is not None:
            if b.get("target_seq") != p["seq"]:
                raise Denied("a record awaiting confirmation must be confirmed or voided before anything else")
            return
        t = st["records"].get(b.get("target_seq"))
        if t is not None and t["type"] == "AUTHORIZED" and b["target_seq"] not in st["voided"] \
                and b["target_seq"] in st["auth_prev"] and b["_seq"] == b["target_seq"] + 2:
            return                       # a yes voided straight after its DONE, before anything rests on it
        if t is None or t["type"] not in ("GRANT_USE", "CANDIDATE") or b["target_seq"] in st["voided"]:
            raise Denied("nothing valid to void")

    def _v_DONE(self, st, b, ts, n):
        p = st["pending"]
        if p is None or b.get("target_seq") != p["seq"] or n != p["seq"] + 1:
            raise Denied("a confirmation must come straight after the record it confirms")

    def _v_ABANDONED(self, st, b, ts):
        d = st["deciding"]
        if d is None or b.get("deciding_seq") != d["_seq"]:
            raise Denied("nothing pending to abandon")

    def _v_STALE(self, st, b, ts):
        gate = b.get("gate")
        self._gate(st, gate)
        hit = sorted(self._closure(st["policy"], gate))
        if sorted(b.get("gates", [])) != hit:
            raise Denied(f"a stale record must cover {gate} and everything after it")
        want = sorted(gid for gid, g in st["grants"].items() if g["gate"] in hit and gid not in st["revoked"])
        if sorted(b.get("revoke", [])) != want:
            raise Denied("a stale record must revoke every live grant it affects")

    # ---------- state, rebuilt from the record book only ----------
    def state(self):
        """Readers take the same lock as writers (no half-written decision is ever seen)
        and go through the same snapshot, so a kept finding a crash left out of the book
        is recorded before anything is shown."""
        with self._locked():
            return self._snapshot()[1]

    def _replay(self, es, skip=()):
        try:
            return self._replay_inner(es, skip)
        except Denied:
            raise
        except Exception as e:
            raise Denied(f"fail closed: a record in the book is broken ({type(e).__name__})")

    @staticmethod
    def _void_skips(es):
        """Records withdrawn before anything was built on them: only their own DONE and
        incident notes sit between the record and its VOID. Their stored build is not needed."""
        out = set()
        for i in range(1, len(es)):
            if es[i]["type"] != "VOID":
                continue
            t = es[i]["body"].get("target_seq")
            if type(t) is not int or not 0 < t < i:
                continue
            if all(e["type"] == "INCIDENT" or (e["type"] == "DONE" and e["body"].get("target_seq") == t)
                   for e in es[t + 1:i]):
                out.add(t)
        return out

    def _replay_inner(self, es, skip=()):
        g0 = es[0]["body"]
        if not isinstance(g0, dict) or "_seq" in g0:
            raise Denied("fail closed: the start record carries the referee's own sequence field")
        if not _is_sha(g0.get("install_salt")):
            raise Denied("fail closed: the start record has no install salt (an older setup): set up again")
        raw, policy = self._policy_read()
        if sha256_hex(raw) != g0.get("policy_sha256"):
            raise Denied("fail closed: policy file changed since setup")
        if not self._policy_ok(policy):
            raise Denied("fail closed: policy malformed")
        st = {"policy": policy, "actors": json.loads(json.dumps(g0.get("actors", {}))), "mode": g0.get("mode"),
              "install": es[0]["hash"], "grants": {}, "revoked": set(), "candidates": {},
              "results": {}, "reviews": {}, "approvals": {}, "nonces": set(), "assigned": {}, "wa_counters": {}, "wa_decided": {}, "released": set(),
              "authorized": {}, "stale": set(), "stale_seq": {}, "failed_builds": {},
              "blocked": {}, "escalations": [], "incidents": [], "grant_uses": [],
              "head": es[-1]["hash"], "seq": es[-1]["seq"], "assigned_seq": {}, "jobs": {}, "deciding": None, "pending": None, "auth_prev": {},
              "void_next": self._void_skips(es)
                           | ({es[-1]["seq"]} if es[-1]["type"] == "CANDIDATE" else set()) | set(skip),
              "prev_seq": 0, "prev_hash": es[0]["hash"], "prev_ts": es[0]["ts"], "voided": set(),
              "records": {0: es[0]}}
        for aid, a in st["actors"].items():
            if (set(a) - ACTOR_FIELDS or a.get("kind") not in KINDS
                    or actor_signer_problem(a, at=int(es[0]["ts"]), approvers=approver_roles(policy))
                    or not ed25519.public_key_ok(bytes.fromhex(a.get("pub_hex", "")))):
                raise Denied(f"fail closed: {aid}'s registered record is unsafe")
        keys = [a["pub_hex"] for a in st["actors"].values()]
        if len(set(keys)) != len(keys):
            raise Denied("fail closed: one signing key is registered for more than one actor")
        for i, e in enumerate(es[1:], start=1):
            t, b, n, ts = e["type"], e["body"], e["seq"], e["ts"]
            st["prev_seq"], st["prev_hash"], st["prev_ts"] = es[i - 1]["seq"], es[i - 1]["hash"], es[i - 1]["ts"]
            try:
                if not isinstance(b, dict) or "_seq" in b:
                    raise Denied("a record body may not carry the referee's own sequence field")
                self._apply(st, t, dict(b, _seq=n), n, ts)
                if t in self.RECEIPT_TYPES:
                    self._check_receipt(t, b, n)
                st["records"][n] = e
            except Denied as d:
                msg = str(d)
                if msg.startswith("ALARM") or "right now" in msg:      # an alarm, or a passing problem
                    raise Denied(f"{msg} (record {n}, {t})")
                raise Denied(f"fail closed: record {n} ({t}) breaks the rules ({msg}): written around the checks")
        st["prev_seq"], st["prev_hash"], st["prev_ts"] = es[-1]["seq"], es[-1]["hash"], es[-1]["ts"]
        return st

    def _apply(self, st, t, b, n, ts):
        if st["pending"] is not None and t not in ("DONE", "VOID"):
            raise Denied("a record awaiting confirmation was neither confirmed nor voided before the next record")
        if t in self.SIGNED:
            self._check_signed(st, t, b)
            st["nonces"].add(b["nonce"])
            who_field, keys, _ = self.SIGNED[t]
            _ok, c, _batch, _w = self._sig_check(st, b[who_field], {k: b[k] for k in keys}, b.get("sig", ""), t)
            if c is not None:
                st["wa_counters"][b[who_field]] = c
        if t == "ACTOR_DOWN":
            self._v_ACTOR_DOWN(st, b, ts)
            st["actors"][b["actor"]]["responsive"] = False
        elif t == "ACTOR_UP":
            self._v_ACTOR_UP(st, b, ts)
            st["actors"][b["actor"]]["responsive"] = True
        elif t == "GRANT":
            self._v_GRANT(st, b, ts)
            st["grants"][b["grant_id"]] = b
        elif t == "GRANT_USE":
            self._v_GRANT_USE(st, b, ts)
            st["pending"] = {"seq": n, "type": t, "body": b}
        elif t == "CANDIDATE":
            if n not in st["void_next"]:          # voided straight after: it never counted, nothing to check
                self._v_CANDIDATE(st, b, ts)
            st["pending"] = {"seq": n, "type": t, "body": b}
        elif t == "DONE":
            self._v_DONE(st, b, ts, n)
            p, st["pending"] = st["pending"], None
            pb = p["body"]
            if p["type"] == "GRANT_USE":
                st["grant_uses"].append(pb)
            elif p["type"] == "CANDIDATE":
                for c in st["candidates"].values():
                    if c["gate"] == pb["gate"] and c.get("closed") is None and not c.get("failed"):
                        c["closed"] = f"superseded by {pb['candidate_id']}"
                st["candidates"][pb["candidate_id"]] = dict(pb, closed=None, failed=None)
            elif p["type"] == "AUTHORIZED":
                st["auth_prev"][p["seq"]] = (st["authorized"].get(pb["gate"]), pb["gate"] in st["stale"])
                st["authorized"][pb["gate"]] = pb
                st["stale"].discard(pb["gate"])
                st["candidates"][pb["candidate_id"]]["closed"] = "authorized"
        elif t == "RESULT":
            self._v_RESULT(st, b, ts, replay=True)
            cand = st["candidates"][b["candidate_id"]]
            st["results"][(b["candidate_id"], b["test_id"])] = b
            if b["outcome"] == "FAIL":
                self._fail_build(st, cand, b["test_id"], f"{b['test_id']} FAIL", n)
        elif t == "REVIEW":
            self._v_REVIEW(st, b, ts)
            cand = st["candidates"][b["candidate_id"]]
            st["reviews"].setdefault((b["candidate_id"], b["gate"]), []).append(b)
            if b["verdict"] != "PASS":
                self._fail_build(st, cand, "review", f"review FAIL by {b['reviewer']}", n)
        elif t == "APPROVAL":
            self._v_APPROVAL(st, b, ts)
            if b["by"] in st["wa_counters"]:
                st["wa_decided"][(b["by"], b["gate"])] = st["wa_counters"][b["by"]]
            cand = st["candidates"][b["candidate_id"]]
            st["approvals"].setdefault((b["gate"], b["candidate_id"]), []).append(b)
            if b["decision"] != "approve":
                role = st["actors"].get(b["by"], {}).get("role")
                self._fail_build(st, cand, "approval", f"{role} rejected this", n)
        elif t == "APPROVAL_BATCH":
            self._apply_batch(st, b, ts, n)
        elif t == "ASSIGN":
            self._v_ASSIGN(st, b, ts)
            key = (b["gate"], b["role"])
            st["assigned"][key] = b["reviewer"]
            st["assigned_seq"][key] = n
            if b["gate"] in st["authorized"] and b["gate"] not in st["stale"]:
                # a yes needs a review from the assigned reviewer AFTER the latest assignment;
                # any later assignment (a new person, or the same one re-signed) re-opens it and
                # everything after it, exactly as it would block a yes not yet given
                self._apply_stale(st, self._closure(st["policy"], b["gate"]), n)
        elif t == "HOLD_RELEASE":
            self._v_HOLD_RELEASE(st, b, ts)
            st["released"].add((b["by"], b["gate"], b["held_counter"]))
            # whatever was decided there before the held decision is not trusted again: a fresh yes is needed
            self._apply_stale(st, self._closure(st["policy"], b["gate"]), n)
        elif t == "JOB_CARD":
            self._v_JOB_CARD(st, b, ts)
            st["policy"]["gates"][b["job"]] = self._job_gate(st, b)
            st["jobs"][b["job"]] = {k: b[k] for k in JOB_CARD_KEYS + ("sig",)}
            for role, who in b["reviewers"].items():     # the same tap assigns the job's reviewers
                st["assigned"][(b["job"], role)] = who
                st["assigned_seq"][(b["job"], role)] = n
        elif t == "DECIDING":
            self._v_DECIDING(st, b, ts)
            st["deciding"] = b
        elif t == "VOID":
            self._v_VOID(st, b, ts)
            st["voided"].add(b["target_seq"])
            if st["pending"] is not None:          # never confirmed: it never counted
                st["pending"] = None
                return
            tr = st["records"][b["target_seq"]]
            if tr["type"] == "AUTHORIZED":            # the yes never counted: back to how it was
                prev, was_stale = st["auth_prev"][b["target_seq"]]
                gate = tr["body"]["gate"]
                if prev is None:
                    st["authorized"].pop(gate, None)
                else:
                    st["authorized"][gate] = prev
                if was_stale:
                    st["stale"].add(gate)
                c = st["candidates"].get(tr["body"]["candidate_id"])
                if c is not None and c.get("closed") == "authorized":
                    c["closed"] = None
            if tr["type"] == "GRANT_USE":
                st["grant_uses"] = [u for u in st["grant_uses"] if u.get("_seq") != b["target_seq"]]
            if tr["type"] == "CANDIDATE":
                vid = tr["body"]["candidate_id"]
                c = st["candidates"].get(vid)
                if c is not None and c.get("closed") is None and not c.get("failed"):
                    c["closed"] = "void (its write did not complete cleanly)"
                for other in st["candidates"].values():   # a void submission supersedes nothing
                    if other.get("closed") == f"superseded by {vid}":
                        other["closed"] = None
        elif t == "ABANDONED":
            self._v_ABANDONED(st, b, ts)
            st["deciding"] = None
        elif t == "AUTHORIZED":
            self._v_AUTHORIZED(st, b, ts)
            st["deciding"] = None
            st["pending"] = {"seq": n, "type": t, "body": b}
        elif t == "STALE":
            self._v_STALE(st, b, ts)
            self._apply_stale(st, b["gates"], n, b.get("revoke", []))
        elif t == "INCIDENT":
            self._check_incident_receipt(st, b, ts, n)
            st["incidents"].append(b)
        elif t == "NOTE":
            pass
        else:
            raise Denied(f"unknown record type {t}")

    def _fail_build(self, st, cand, what, why, n):
        """A FAIL kills the build. One count per failed build toward the cap; reaching the
        cap blocks the gate AND records the escalation (derived, so it can't be lost).
        If it was the authorized build, the gate and its dependents re-open right here."""
        if cand.get("failed"):
            return
        was_authorized = cand.get("closed") == "authorized"
        cand["failed"] = why
        gate = cand["gate"]
        if self._fresh(st, gate, cand):
            st["failed_builds"].setdefault(gate, set()).add(cand["candidate_id"])
            cap = st["policy"].get("repair_cap", 3)
            if len(st["failed_builds"][gate]) >= cap and gate not in st["blocked"]:
                reason = f"{cap} builds failed at {gate} (tests, reviews or rejections; last: {why}): escalate to Human Sign-Off"
                st["blocked"][gate] = {"reason": reason}
                st["escalations"].append({"gate": gate, "to": "human_sign_off", "reason": reason, "seq": n})
        a = st["authorized"].get(gate)
        if was_authorized and a and a["candidate_id"] == cand["candidate_id"] and gate not in st["stale"]:
            self._apply_stale(st, self._closure(st["policy"], gate), n)

    def _upstream(self, st, gate):
        """Every gate this one depends on, directly or not."""
        out, todo = set(), [gate]
        while todo:
            g = st["policy"]["gates"].get(todo.pop(), {})
            for pre in g.get("requires_gates", []):
                if pre not in out:
                    out.add(pre); todo.append(pre)
        return sorted(out)

    def _closure(self, policy, gate):
        hit, frontier = {gate}, [gate]
        while frontier:
            cur = frontier.pop()
            for name, g in policy["gates"].items():
                if cur in g.get("requires_gates", []) and name not in hit:
                    hit.add(name); frontier.append(name)
        return hit

    def _apply_stale(self, st, gates, n, revoke=()):
        st["stale"].update(gates)
        for gname in gates:
            st["stale_seq"][gname] = n
        st["revoked"].update(revoke)
        st["revoked"].update(gid for gid, g in st["grants"].items() if g["gate"] in gates)

    def _fresh(self, st, gate, rec):
        return rec["_seq"] > st["stale_seq"].get(gate, -1)

    # ---------- readiness and THE decision ----------
    def _gate(self, st, gate):
        g = st["policy"]["gates"].get(gate)
        if not g:
            raise Denied(f"no such gate {gate}")
        return g

    def _roles_problem(self, st, gate):
        for role in self._gate(st, gate).get("required_roles", []):
            who = st["assigned"].get((gate, role))
            if not who:
                return f"{gate}: no {role} assigned by a person: blocked"
            if not st["actors"].get(who, {}).get("responsive", True):
                return f"{gate}: the assigned {role} ({who}) is not responding: blocked"
        return None

    def _prereq_problem(self, st, gate, seen=None):
        seen = seen if seen is not None else {gate}
        for pre in self._gate(st, gate).get("requires_gates", []):
            if pre in seen:
                return f"policy loop at {pre}: refused"
            if pre not in st["policy"]["gates"]:
                return f"prerequisite {pre} is not in the policy"
            if pre in st["blocked"]:
                return f"prerequisite {pre} is blocked: {st['blocked'][pre]['reason']}"
            if pre not in st["authorized"] or pre in st["stale"]:
                return f"prerequisite {pre} not authorized"
            bad = self._roles_problem(st, pre)
            if bad:
                return f"prerequisite {bad}"
            bad = self._prereq_problem(st, pre, seen | {pre})
            if bad:
                return bad
        return None

    def _not_held(self, st, gate):
        """Nothing new goes ahead on a held gate, or on a gate resting on one."""
        for g_ in [gate] + sorted(self._upstream(st, gate)):
            h = self._held(st, g_)
            if h is not None:
                raise Denied(f"{g_} is held: a tapped decision by {h['who']} naming it could not be written to the "
                             f"book (see the incident); {h['who']} must tap again to decide it")

    def _gate_ready(self, st, gate):
        g = self._gate(st, gate)
        self._not_held(st, gate)
        bad = self._prereq_problem(st, gate)
        if bad:
            raise Denied(bad)
        if gate in st["blocked"]:
            raise Denied(f"{gate} is blocked: {st['blocked'][gate]['reason']}")
        bad = self._roles_problem(st, gate)
        if bad:
            raise Denied(f"required role check: {bad}")
        if not g.get("required_tests"):
            raise Denied(f"{gate} lists no required tests: refused (fail closed)")
        return g

    def _needs_art(self, g):
        # v0.29: one approver (Human Sign-Off); an art gate says so with its own setting
        return g.get("needs_art_ref") is True or "art" in g.get("required_approvals", [])

    def _decision_problem(self, st, gate, cid, live):
        """THE decision check. authorize() runs it live (twice: before and inside the
        write); the re-read runs it on every AUTHORIZED record. None or the reason."""
        g = st["policy"]["gates"].get(gate)
        if not g:
            return f"no such gate {gate}"
        for g_ in [gate] + sorted(self._upstream(st, gate)):     # the gate itself or anything it rests on
            h = self._held(st, g_)
            if h is not None:
                return (f"{g_} is held: a tapped decision by {h['who']} naming it could not be written to the book "
                        f"(see the incident); {h['who']} must tap again to decide it")
        if gate in st["authorized"] and gate not in st["stale"]:
            return f"{gate} is already authorized"
        try:
            self._gate_ready(st, gate)
        except Denied as d:
            return str(d)
        cand = st["candidates"].get(cid)
        if not cand or cand["gate"] != gate:
            return "no matching build"
        if not self._fresh(st, gate, cand):
            return "the build was submitted before the gate went stale"
        if cand.get("failed"):
            return f"this build failed ({cand['failed']}): submit a repaired build"
        if cand.get("closed"):
            return f"this build is closed ({cand['closed']})"
        where = [os.path.join(self.store, cand["artifact_sha256"])]   # the yes authorizes this copy only
        for path in where:
            try:
                if sha256_hex(open(path, "rb").read()) != cand["artifact_sha256"]:
                    return "the build changed after it was submitted"
            except OSError:
                return "the build file is gone"
        if self._needs_art(g) and not cand.get("art_ref"):
            return "art gate with no art revision"
        bad = self._job_card_problem(st, g, cand.get("art_ref"))
        if bad:
            return bad
        if cand.get("art_ref"):
            try:
                self._art_problem(cand["art_ref"])
            except Denied as d:
                return str(d)
        last_result = 0
        for t in g["required_tests"]:
            r = st["results"].get((cid, t))
            if not r or not self._fresh(st, gate, r):
                return f"required test {t} has no result (not run counts as fail)"
            if r["outcome"] != "PASS":
                return f"required test {t} is {r['outcome']}"
            try:
                self._log_problem(r, cand, raise_alarm=False)
            except Denied as d:
                return str(d)
            last_result = max(last_result, r["_seq"])
        last_review = last_result
        if g.get("needs_review", True):
            roles = list(g.get("required_roles", []))
            reviews = [r for r in st["reviews"].get((cid, gate), []) if self._fresh(st, gate, r)]
            if any(r["verdict"] != "PASS" for r in reviews):
                return "an independent review failed this build"
            if roles:
                for role in roles:
                    who_id = st["assigned"].get((gate, role))
                    since = max(last_result, st["assigned_seq"].get((gate, role), -1))
                    mine = [r for r in reviews if r["reviewer"] == who_id and r["role"] == role and r["_seq"] > since]
                    if not mine:
                        return f"no review from the assigned {role} after the tests"
                    if not st["actors"].get(who_id, {}).get("responsive", True):
                        return "the reviewer who passed it is not responding now"
                    last_review = max(last_review, max(r["_seq"] for r in mine))
            else:
                mine = [r for r in reviews if r["_seq"] > last_result]
                if not mine:
                    return "no review from an independent reviewer after the tests"
                if not all(st["actors"].get(r["reviewer"], {}).get("responsive", True) for r in mine):
                    return "the reviewer who passed it is not responding now"
                last_review = max(r["_seq"] for r in mine)
        apps = [a for a in st["approvals"].get((gate, cid), []) if self._fresh(st, gate, a)]
        for who in g.get("required_approvals", []):
            mine = [a for a in apps if st["actors"].get(a["by"], {}).get("role") == who
                    and st["actors"].get(a["by"], {}).get("kind") == "human"]
            if any(a["decision"] != "approve" for a in mine):
                return f"{who} rejected this"
            mine = [a for a in mine if a["_seq"] > last_review]
            if not mine:
                return f"missing approval from {who} (after the tests and review)"
        return None

    # ---------- live calls: build the record, run its validator, commit ----------
    INCIDENT_WORDS = ("signature", "already used", "not allowed", "dependency", "ambiguous", "not the assigned",
                      "no approval authority", "probe")

    def _validate(self, st, typ, b, ts, data=None):
        """The one rule set for a record: the signature, then the record type's validator.
        Used by every live call (before AND inside the write) and by every re-read."""
        if typ in self.SIGNED:
            self._check_signed(st, typ, b)
        v = getattr(self, f"_v_{typ}")
        if typ == "CANDIDATE":
            v(st, b, ts, data=data)
        else:
            v(st, b, ts)

    def _validate_msg(self, st, typ, body, ts, data=None):
        try:
            self._validate(st, typ, dict(body, _seq=st["seq"] + 1), ts, data)
        except Denied as d:
            return str(d)
        return None

    def _live(self, typ, body, data=None, before_write=None, final_data=None):
        """A first check (to refuse early), then the binding check INSIDE the write: the
        clock is read there, the record is checked at that time and stamped with it, so
        a grant can't expire between the check and the write, and the re-read sees
        exactly what was checked. final_data=None makes the binding check read the
        referee's own stored copies, not the caller's bytes."""
        with self._locked():
            entries, st = self._snapshot()
            try:
                self._validate(st, typ, dict(body, _seq=st["seq"] + 1), self.now(), data)
            except Denied as d:
                msg = str(d)
                if any(w in msg for w in self.INCIDENT_WORDS):
                    self._commit("INCIDENT", {"what": msg, "type": typ}, entries)
                raise
            self._secret_safe(typ, body)          # before ANY kept copy (a review or approval receipt too)
            if before_write:
                before_write()
            def still_in_time(rec):
                if self._test_hook_after_grant_write:
                    hook, self._test_hook_after_grant_write = self._test_hook_after_grant_write, None
                    hook()
                g = self._last_st["grants"].get(body["grant_id"])
                if g is not None and not (self.now() <= g["expires"]):
                    # the grant ran out before the write finished: the step doesn't count
                    return "grant expired while the request was being written: it does not count"
                return None
            rec = self._commit(typ, body, entries,
                               recheck=lambda st2, lines, ts: self._validate_msg(st2, typ, body, ts, final_data),
                               inputs=lambda st2: self._inputs(st2, typ, body),
                               after_ok=still_in_time if typ in ("GRANT_USE", "CANDIDATE") else None)
            self._reported_durable(typ)
            return rec

    def mark_down(self, actor_id, reason):
        """Anyone may report an agent as not responding (it only makes things stricter)."""
        _no_secret(str(reason), "the reason")
        return self._live("ACTOR_DOWN", {"actor": actor_id, "reason": str(reason)})

    def mark_up(self, actor_id, human_id, nonce, sig):
        """Bringing an agent back needs a person's signature."""
        return self._live("ACTOR_UP", {"actor": actor_id, "nonce": nonce, "by": human_id, "sig": sig})

    def worker_claim(self, actor_id, text):
        """A worker saying 'all pass' is stored as a note. It never counts."""
        _no_secret(str(text), "the note")
        return self._append("NOTE", {"by": str(actor_id), "text": str(text)})

    def assign_reviewer(self, human_id, gate, role, reviewer, nonce, sig):
        """A person assigns (or substitutes) the reviewer for a gate role, on record. Reviews
        filed before the newest assignment no longer count for that role."""
        return self._live("ASSIGN", {"gate": gate, "role": role, "reviewer": reviewer, "nonce": nonce,
                                     "by": human_id, "sig": sig})

    def add_job_card(self, human_id, job, title, targets, reviewers, nonce, sig):
        """v0.40 Phase One (Referee In-Flight): ONE tap opens job gate `job` from the rulebook's
        job_template, locks its targets and assigns its reviewers (role -> reviewer).
        Signed fields: job, title, targets, reviewers, nonce. A retry of the very same card after an
        unclear write returns the card already in the book (nothing is written twice)."""
        try:                                       # frozen: the caller can't change it mid-write
            body = json.loads(json.dumps({"job": job, "title": title, "targets": targets, "reviewers": reviewers,
                                          "nonce": nonce, "by": human_id, "sig": sig}))
        except (TypeError, ValueError):
            raise Denied("a job card must be plain data")
        with self._locked():                       # a retry after an unclear write: the card is already in the
            have = self._snapshot()[1]["jobs"].get(body["job"]) if isinstance(body["job"], str) else None
            if have is not None and have == {k: body[k] for k in JOB_CARD_KEYS + ("sig",)}:
                try:                               # book -- acknowledged only once THAT copy is on disk: one
                    with open(self.ledger_path, "r+b") as f:  # handle is synced and then read back
                        os.fsync(f.fileno())
                        f.seek(0)
                        raw = f.read()
                except OSError as e:
                    raise Denied(f"the card is in the book but the book can't be made durable right now "
                                 f"({type(e).__name__}): retry")
                try:                               # the synced bytes must be a valid, stamped book holding
                    es = self._verify_text(raw.decode("utf-8"), self._key())   # exactly this signed card
                except UnicodeDecodeError:
                    raise Denied("the synced book can't be read back: retry")
                if not any(e["type"] == "JOB_CARD" and e["body"] == have for e in es):
                    raise Denied("the card could not be read back from the synced book: retry")
                return {"type": "JOB_CARD", "body": have, "already": True}
        return self._live("JOB_CARD", body)

    def release_hold(self, human_id, gate, held_counter, nonce, sig):
        """The person whose kept decision (key counter `held_counter`) holds `gate` taps to release that one
        hold (signed: gate, held_counter, nonce). The gate and everything after it go stale: a fresh yes is
        needed before anything there counts again."""
        return self._live("HOLD_RELEASE", {"gate": gate, "held_counter": held_counter, "nonce": nonce,
                                           "by": human_id, "sig": sig})

    def job_card(self, job):
        """The tapped card for a job (its locked targets), or None."""
        return self.state()["jobs"].get(job)

    def job_manifest(self, job):
        """The bytes a job build hands over as its art file (the card's target list)."""
        st = self.state()
        if job not in st["jobs"]:
            raise Denied(f"no job card {job}")
        return self._job_manifest(st, st["jobs"][job])

    def request_grant(self, actor_id, gate, actions, ttl_s=3600, nonce=None, sig=None):
        actions = [a for a in list(actions)]
        if not isinstance(ttl_s, (int, float)) or isinstance(ttl_s, bool) or not math.isfinite(ttl_s):
            raise Denied("grant length must be a finite number between 1 second and 1 day")
        with self._locked():
            now = self.now()
            gid = "G-" + secrets.token_hex(8)
            body = {"actor": actor_id, "gate": gate, "actions": actions, "ttl_s": ttl_s, "nonce": nonce,
                    "grant_id": gid, "issued": now, "expires": now + ttl_s, "sig": sig}
            return self._live("GRANT", body)["body"]

    def use_grant(self, grant_id, actor_id, action, nonce, sig):
        """A worker proves it holds the grant (signed) before doing a step; the use is logged."""
        self._live("GRANT_USE", {"grant_id": grant_id, "action": action, "nonce": nonce, "actor": actor_id, "sig": sig})
        return True

    check_grant = use_grant

    def submit_candidate(self, actor_id, grant_id, artifact_path, art_ref=None, deps=(), nonce=None, sig=None,
                         art_path=None):
        """The referee reads the file ONCE, hashes those bytes, scans their dependencies,
        and stores those same bytes. An art revision comes as a file too; the referee keeps
        a copy and the revision IS that copy's fingerprint."""
        deps = [d for d in list(deps)]
        try:
            data = open(artifact_path, "rb").read()
        except OSError:
            raise Denied("build file unreadable")
        _no_secret(data, "the build file")
        sha = sha256_hex(data)
        art = None
        if art_path is not None:
            try:
                art = open(art_path, "rb").read()
            except OSError:
                raise Denied("art file unreadable")
            if art_ref != sha256_hex(art):
                raise Denied("the art revision must be the fingerprint of the art file handed over")
            _no_secret(art, "the art file")
        with self._locked():
            entries, st = self._snapshot()
            g = st["grants"].get(grant_id)
            body = {"grant_id": grant_id, "artifact_sha256": sha, "art_ref": art_ref, "deps": deps, "nonce": nonce,
                    "candidate_id": self._candidate_id(st, g["gate"] if g else None, sha, st["seq"] + 1),
                    "gate": g["gate"] if g else None, "by": actor_id,
                    "artifact_path": os.path.abspath(artifact_path), "sig": sig}

            self._secret_safe("CANDIDATE", body)  # caller values checked BEFORE anything is kept

            def keep(folder, name, raw):
                os.makedirs(folder, exist_ok=True)
                path = os.path.join(folder, name)
                if os.path.exists(path):
                    try:                          # checked and forced to disk through ONE open file
                        same = _verify_sync(path, name)
                    except OSError as e:
                        raise Denied(f"fail closed: the stored copy {name[:12]} can't be synced right now ({type(e).__name__}): retry")
                    if not same:
                        raise Denied(f"ALARM: the referee's existing stored copy {name[:12]} is damaged")
                else:
                    _write_durable(path, raw)

            if art is not None:                 # content-addressed: kept before the checks, like raw logs
                keep(self.art_store, art_ref, art)
            elif art_ref is not None and _is_sha(art_ref):
                ap = os.path.join(self.art_store, str(art_ref))   # cited by fingerprint alone: the kept copy
                try:                                               # must be there, match, pass the secret
                    with open(ap, "rb+") as f:                     # check and be on disk (ONE open file)
                        kept_art = f.read()
                        if sha256_hex(kept_art) != art_ref:
                            raise Denied(f"ALARM: the referee's existing art copy {str(art_ref)[:12]} is damaged")
                        os.fsync(f.fileno())
                except OSError:
                    raise Denied("the referee has no copy of that art revision it can check and sync right now")
                _no_secret(kept_art, "the kept art file")

            def store():
                keep(self.store, sha, data)
            # first check on the caller's bytes; the binding check (inside the write) reads the STORED copy
            self._live("CANDIDATE", body, data=data, before_write=store, final_data=None)
            return body["candidate_id"]

    def record_result(self, runner_id, candidate_id, test_id, outcome, evidence_path, nonce, sig, tested_sha256=None):
        """The trusted runner hands over the RAW LOG FILE. The referee reads it once,
        keeps a copy, and checks it says this test, these exact bytes, this outcome, the
        current held-out fixtures and the current runner program."""
        try:
            log = open(evidence_path, "rb").read()
        except (OSError, TypeError):
            raise Denied("no raw evidence attached (the runner must hand over the raw log file)")
        if not log.strip():
            raise Denied("no raw evidence attached (the raw log is empty)")
        _no_secret(log, "the raw log")
        ev = sha256_hex(log)
        body = {"candidate_id": candidate_id, "test_id": test_id, "outcome": outcome, "evidence_sha256": ev,
                "tested_sha256": tested_sha256, "nonce": nonce, "runner": runner_id, "sig": sig}
        self._secret_safe("RESULT", body)        # caller values checked BEFORE anything is kept
        with self._locked():
            entries, st = self._snapshot()
            cand = st["candidates"].get(candidate_id)
            body["gate"] = cand["gate"] if cand else None
            os.makedirs(self.evidence_store, exist_ok=True)
            epath = os.path.join(self.evidence_store, ev)
            if not os.path.exists(epath):
                _write_durable(epath, log)        # on disk BEFORE the record that rests on it
            else:
                try:                              # checked and forced to disk through ONE open file
                    same = _verify_sync(epath, ev)
                except OSError as e:
                    raise Denied(f"fail closed: raw log {ev[:12]} can't be synced right now ({type(e).__name__}): retry")
                if not same:
                    raise Denied(f"ALARM: the referee's existing copy of raw log {ev[:12]} is damaged")
            return self._live("RESULT", body, before_write=lambda: self._keep_record("RESULT", body))

    def record_review(self, reviewer_id, candidate_id, verdict, nonce, sig):
        with self._locked():
            entries, st = self._snapshot()
            cand = st["candidates"].get(candidate_id)
            rv = st["actors"].get(reviewer_id, {})
            body = {"candidate_id": candidate_id, "verdict": verdict, "nonce": nonce, "reviewer": reviewer_id,
                    "gate": cand["gate"] if cand else None, "role": rv.get("role"), "sig": sig}
            return self._live("REVIEW", body, before_write=lambda: self._keep_record("REVIEW", body))

    def record_approval(self, human_id, gate, candidate_id, decision, nonce, sig, art_ref=None):
        body = {"gate": gate, "candidate_id": candidate_id, "decision": decision, "nonce": nonce,
                "art_ref": art_ref, "by": human_id, "sig": sig}
        return self._live("APPROVAL", body, before_write=lambda: self._keep_record("APPROVAL", body))

    def record_approval_batch(self, human_id, sig):
        """Record one tapped report: ONE record holding the whole list. Every item is checked in order
        (each sees what the ones before it did) inside the write; any item refused = nothing recorded.
        A crash leaves all of it or none of it. Calling again after it went in is refused (already used)."""
        body = {"by": human_id, "sig": sig}
        return self._live("APPROVAL_BATCH", body, before_write=lambda: self._keep_record("APPROVAL_BATCH", body))

    def invalidate(self, gate, reason):
        """Something a gate depended on changed. It and everything after it go stale,
        and every live grant there is revoked (the re-read checks the record is complete)."""
        with self._locked():
            entries, st = self._snapshot()
            self._gate(st, gate)
            hit = sorted(self._closure(st["policy"], gate))
            revoke = sorted(gid for gid, g in st["grants"].items() if g["gate"] in hit and gid not in st["revoked"])
            _no_secret(str(reason), "the reason")
            return self._live("STALE", {"gate": gate, "gates": hit, "reason": str(reason), "revoke": revoke})

    # ---------- the one door ----------
    def authorize(self, gate, candidate_id, expect_head):
        """A yes is written in two steps. DECIDING records every check (inside the write).
        Then everything the yes rests on -- the inputs, the record book itself and the
        referee key -- is fingerprinted again. Only if nothing moved is AUTHORIZED written,
        straight after, with its own checks run once more inside that write. Until then
        nothing is authorized: a reader (who must wait for the lock anyway) sees no yes,
        and a crash leaves a decision with no yes, abandoned on the next call."""
        with self._locked():
            entries, st = self._snapshot()
            if st["head"] != expect_head:
                raise Denied("stale: the record book changed since you looked")
            self._anchor_at_head(entries)
            bad = self._decision_problem(st, gate, candidate_id, live=True)
            if bad:
                if "changed after" in bad:
                    self._commit("INCIDENT", {"what": "build changed after submit", "candidate": candidate_id}, entries)
                raise Denied(bad)
            cand = st["candidates"][candidate_id]
            a = self._load_anchor()
            body = {"gate": gate, "candidate_id": candidate_id, "artifact_sha256": cand["artifact_sha256"],
                    "use_copy": os.path.abspath(os.path.join(self.store, cand["artifact_sha256"])),
                    "anchor_seq": a["seq"], "anchor_hash": a["hash"]}

            def first(st2, lines, ts):          # runs INSIDE the write, on what the write handle read
                self._anchor_at_head(lines)
                return (self._validate_msg(st2, "DECIDING", body, ts)
                        or self._decision_problem(st2, gate, candidate_id, live=True))
            inputs = lambda st2: self._inputs(st2, "AUTHORIZED", body)
            dec = self._commit("DECIDING", body, entries, recheck=first, inputs=inputs)
            st_used, fp0 = self._last_st, self._last_fp0
            if self._test_hook_after_write:
                hook, self._test_hook_after_write = self._test_hook_after_write, None
                hook()
            if not self._book_matches(entries):
                # someone wrote around the lock: nothing more is appended; the dangling decision
                # is abandoned by the next call (and the stranger's line fails the re-read if forged)
                raise Denied("fail closed: the record book changed during the decision: no yes was given")
            try:
                fp2 = inputs(st_used)
            except Denied as d:                   # an input that can't be read now never matches
                fp2 = dict(fp0, **{f"unreadable: {str(d).replace('fail closed: ', '')}": "x"})
            if fp2 != fp0:
                moved = sorted(k for k in set(fp0) | set(fp2) if fp0.get(k) != fp2.get(k))
                why = f"inputs changed during the decision ({', '.join(moved)})"
                self._commit("ABANDONED", {"deciding_seq": dec["seq"], "reason": why}, entries)
                self._commit("INCIDENT", {"what": "ALARM: " + why, "candidate": candidate_id}, entries)
                raise Denied(f"fail closed: {why}: no yes was given")
            yes = {"gate": gate, "candidate_id": candidate_id, "deciding_seq": dec["seq"],
                   "artifact_sha256": body["artifact_sha256"], "use_copy": body["use_copy"]}

            def second(st3, lines, ts):
                return (self._validate_msg(st3, "AUTHORIZED", yes, ts)
                        or self._decision_problem(st3, gate, candidate_id, live=True))
            # the yes itself is fingerprinted too: anything that moves after its last check withdraws it
            return self._commit("AUTHORIZED", yes, entries, recheck=second, inputs=inputs, same_as=fp0)

    # ---------- what the humans see ----------
    def candidate_report(self, candidate_id):
        st = self.state()
        cand = st["candidates"].get(candidate_id)
        if not cand:
            return "unknown build"
        g = st["policy"]["gates"][cand["gate"]]
        rows = []
        for t in g.get("required_tests", []):
            r = st["results"].get((candidate_id, t))
            rows.append(f"{t}: {r['outcome'] if r else 'MISSING'}")
        if cand.get("failed"):
            rows.append(f"build failed: {cand['failed']}")
        return "; ".join(rows)

    def board(self):
        try:
            st = self.state()
        except Denied as d:
            return f"REFEREE STOPPED: {d}"
        except Exception as e:
            return f"REFEREE STOPPED: unexpected error ({type(e).__name__})"
        lines = [f"Mode: {st['mode']} (catches tampering; cannot block it on this PC)"]
        try:
            a = self._load_anchor()
            lag = st["seq"] - a["seq"]
            lines.append(f"Outside copy: {lag} record(s) behind the book" + ("" if lag == 0 else " (copy it out before any decision)"))
        except Denied as d:
            lines.append(f"Outside copy: {d}")
        for name in st["policy"]["gates"]:
            try:
                self._not_held(st, name)
                held = None
            except Denied as d:
                held = str(d)
            if held is not None:                  # a tapped decision is waiting: nothing here may proceed
                s = ("Authorized, HELD: " if name in st["authorized"] and name not in st["stale"] else "HELD: ") + held
            elif name in st["blocked"]:
                s = "Blocked: " + st["blocked"][name]["reason"]
            elif name in st["stale"]:
                s = "Stale (needs re-check)"
            elif name in st["authorized"]:
                hold = self._prereq_problem(st, name) or self._roles_problem(st, name)
                s = "Authorized" if not hold else f"Authorized, ON HOLD ({hold})"
            else:
                s = "Not authorized"
            lines.append(f"{name}: {s}")
        for e in st["escalations"]:
            who = "Human Sign-Off" if e["to"] == "human_sign_off" else e["to"]
            lines.append(f"Escalated to {who}: {e['gate']} ({e['reason']})")
        lines.append(f"Incidents: {len(st['incidents'])}")
        return "\n".join(lines)


def worker_ask(ref_callable, *a, **kw):
    """How a worker asks the referee. If the referee can't be reached: NO."""
    try:
        return ref_callable(*a, **kw)
    except Exception as e:
        if type(e).__name__ == "Denied":
            raise
        raise Denied(f"fail closed: referee unavailable ({type(e).__name__})")
