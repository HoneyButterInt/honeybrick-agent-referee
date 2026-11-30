"""
Human Sign-Off: sign a referee record with a tap on a security key (YubiKey 5, FIDO2, Ed25519).

Windows only. Python standard library only. Uses Windows' own WebAuthn API (webauthn.dll,
Windows 10 1903 or later; the same API web browsers use). Windows shows its own prompt;
the person touches the key (and types the key's PIN if Windows asks). Nothing is installed.

Written from Microsoft's published webauthn.h (structure versions 1 only).

Commands:
  python signoff.py check
      Is the Windows WebAuthn API here, and which version?
  python signoff.py register [--rp referee.local] [--name "Human Sign-Off"]
      Makes a new Ed25519 credential on the key (touch it) and asks the key for its factory
      attestation (proof, signed by the maker, that the key is real hardware). Prints the actor
      record to give the referee at setup: {"kind": "human", "vendor": "human", "role":
      "human_sign_off", "signer": "webauthn", "rp_id", "cred_id", "pub_hex", "attestation",
      "client_data"}. The referee checks the attestation. Register the backup key too.
  python signoff.py sign --actor-file actor.json --install <install id> --payload payload.json
      Signs one record (touch the key). payload.json holds the record's signed fields, e.g. for
      an approval: {"gate", "candidate_id", "decision", "nonce", "art_ref"}. Prints the signature
      ("wa1:...") to pass to the referee (record_approval, assign_reviewer, mark_up).
  python signoff.py sign-batch --actor-file actor.json --install <install id> --items items.json
      One tap for a whole report. items.json is a list of approval records' signed fields
      (1 to 50). Prints the report signature ("wab1:...") to pass to record_approval_batch, which
      records the whole report as one record (all of it, or none of it).

The referee checks every tap: right site name (rp_id), a touch (user present), the PIN when the
actor was registered with "require_uv": true, the challenge is this exact record, a valid Ed25519
signature from the registered key, and a counter that goes up.
"""
import argparse, base64, ctypes, hashlib, json, sys
from ctypes import wintypes

COSE_EDDSA = -8
ATTACH_CROSS_PLATFORM = 2          # a security key, not Windows Hello on this PC
UV_REQUIRED, UV_PREFERRED, UV_DISCOURAGED = 1, 2, 3
ATTEST_DIRECT = 3                  # webauthn.h: WEBAUTHN_ATTESTATION_CONVEYANCE_PREFERENCE_DIRECT


def canon(obj):
    """Must match the referee's _canon exactly."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def b64url(data):
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode("ascii")


# ---------- webauthn.h structures (version 1 of each) ----------
class RP_INFO(ctypes.Structure):
    _fields_ = [("dwVersion", wintypes.DWORD), ("pwszId", wintypes.LPCWSTR),
                ("pwszName", wintypes.LPCWSTR), ("pwszIcon", wintypes.LPCWSTR)]


class USER_INFO(ctypes.Structure):
    _fields_ = [("dwVersion", wintypes.DWORD), ("cbId", wintypes.DWORD), ("pbId", ctypes.POINTER(ctypes.c_ubyte)),
                ("pwszName", wintypes.LPCWSTR), ("pwszIcon", wintypes.LPCWSTR), ("pwszDisplayName", wintypes.LPCWSTR)]


class COSE_PARAM(ctypes.Structure):
    _fields_ = [("dwVersion", wintypes.DWORD), ("pwszCredentialType", wintypes.LPCWSTR), ("lAlg", wintypes.LONG)]


class COSE_PARAMS(ctypes.Structure):
    _fields_ = [("cCredentialParameters", wintypes.DWORD), ("pCredentialParameters", ctypes.POINTER(COSE_PARAM))]


class CLIENT_DATA(ctypes.Structure):
    _fields_ = [("dwVersion", wintypes.DWORD), ("cbClientDataJSON", wintypes.DWORD),
                ("pbClientDataJSON", ctypes.POINTER(ctypes.c_ubyte)), ("pwszHashAlgId", wintypes.LPCWSTR)]


class CREDENTIAL(ctypes.Structure):
    _fields_ = [("dwVersion", wintypes.DWORD), ("cbId", wintypes.DWORD), ("pbId", ctypes.POINTER(ctypes.c_ubyte)),
                ("pwszCredentialType", wintypes.LPCWSTR)]


class CREDENTIALS(ctypes.Structure):
    _fields_ = [("cCredentials", wintypes.DWORD), ("pCredentials", ctypes.POINTER(CREDENTIAL))]


class EXTENSIONS(ctypes.Structure):
    _fields_ = [("cExtensions", wintypes.DWORD), ("pExtensions", ctypes.c_void_p)]


class MAKE_CRED_OPTIONS(ctypes.Structure):      # version 1
    _fields_ = [("dwVersion", wintypes.DWORD), ("dwTimeoutMilliseconds", wintypes.DWORD),
                ("CredentialList", CREDENTIALS), ("Extensions", EXTENSIONS),
                ("dwAuthenticatorAttachment", wintypes.DWORD), ("bRequireResidentKey", wintypes.BOOL),
                ("dwUserVerificationRequirement", wintypes.DWORD),
                ("dwAttestationConveyancePreference", wintypes.DWORD), ("dwFlags", wintypes.DWORD)]


class GET_ASSERTION_OPTIONS(ctypes.Structure):  # version 1
    _fields_ = [("dwVersion", wintypes.DWORD), ("dwTimeoutMilliseconds", wintypes.DWORD),
                ("CredentialList", CREDENTIALS), ("Extensions", EXTENSIONS),
                ("dwAuthenticatorAttachment", wintypes.DWORD),
                ("dwUserVerificationRequirement", wintypes.DWORD), ("dwFlags", wintypes.DWORD)]


class ATTESTATION(ctypes.Structure):            # the fields read here exist from version 1
    _fields_ = [("dwVersion", wintypes.DWORD), ("pwszFormatType", wintypes.LPCWSTR),
                ("cbAuthenticatorData", wintypes.DWORD), ("pbAuthenticatorData", ctypes.POINTER(ctypes.c_ubyte)),
                ("cbAttestation", wintypes.DWORD), ("pbAttestation", ctypes.POINTER(ctypes.c_ubyte)),
                ("dwAttestationDecodeType", wintypes.DWORD), ("pvAttestationDecode", ctypes.c_void_p),
                ("cbAttestationObject", wintypes.DWORD), ("pbAttestationObject", ctypes.POINTER(ctypes.c_ubyte)),
                ("cbCredentialId", wintypes.DWORD), ("pbCredentialId", ctypes.POINTER(ctypes.c_ubyte))]


class ASSERTION(ctypes.Structure):              # the fields read here exist from version 1
    _fields_ = [("dwVersion", wintypes.DWORD),
                ("cbAuthenticatorData", wintypes.DWORD), ("pbAuthenticatorData", ctypes.POINTER(ctypes.c_ubyte)),
                ("cbSignature", wintypes.DWORD), ("pbSignature", ctypes.POINTER(ctypes.c_ubyte)),
                ("Credential", CREDENTIAL),
                ("cbUserId", wintypes.DWORD), ("pbUserId", ctypes.POINTER(ctypes.c_ubyte))]


def _buf(data):
    b = (ctypes.c_ubyte * max(1, len(data))).from_buffer_copy(data or b"\0")
    return b, ctypes.cast(b, ctypes.POINTER(ctypes.c_ubyte))


def _bytes(ptr, n):
    return bytes(ctypes.cast(ptr, ctypes.POINTER(ctypes.c_ubyte * n)).contents) if n else b""


def _api():
    if sys.platform != "win32":
        raise SystemExit("signoff.py runs on Windows only (it uses Windows' own WebAuthn API).")
    try:
        dll = ctypes.WinDLL("webauthn.dll")
    except OSError:
        raise SystemExit("Windows WebAuthn API not found (needs Windows 10 version 1903 or later).")
    dll.WebAuthNGetApiVersionNumber.restype = wintypes.DWORD
    dll.WebAuthNGetErrorName.restype = wintypes.LPCWSTR
    dll.WebAuthNGetErrorName.argtypes = [ctypes.c_long]
    dll.WebAuthNAuthenticatorMakeCredential.restype = ctypes.c_long
    dll.WebAuthNAuthenticatorMakeCredential.argtypes = [
        wintypes.HWND, ctypes.POINTER(RP_INFO), ctypes.POINTER(USER_INFO), ctypes.POINTER(COSE_PARAMS),
        ctypes.POINTER(CLIENT_DATA), ctypes.POINTER(MAKE_CRED_OPTIONS), ctypes.POINTER(ctypes.POINTER(ATTESTATION))]
    dll.WebAuthNAuthenticatorGetAssertion.restype = ctypes.c_long
    dll.WebAuthNAuthenticatorGetAssertion.argtypes = [
        wintypes.HWND, wintypes.LPCWSTR, ctypes.POINTER(CLIENT_DATA), ctypes.POINTER(GET_ASSERTION_OPTIONS),
        ctypes.POINTER(ctypes.POINTER(ASSERTION))]
    dll.WebAuthNFreeCredentialAttestation.argtypes = [ctypes.POINTER(ATTESTATION)]
    dll.WebAuthNFreeCredentialAttestation.restype = None
    dll.WebAuthNFreeAssertion.argtypes = [ctypes.POINTER(ASSERTION)]
    dll.WebAuthNFreeAssertion.restype = None
    return dll


def _hwnd():
    u = ctypes.windll.user32
    k = ctypes.windll.kernel32
    k.GetConsoleWindow.restype = wintypes.HWND
    u.GetForegroundWindow.restype = wintypes.HWND
    return k.GetConsoleWindow() or u.GetForegroundWindow()


def _fail(dll, hr, what):
    name = dll.WebAuthNGetErrorName(hr) or "unknown error"
    raise SystemExit(f"{what} failed: {name} (0x{hr & 0xFFFFFFFF:08x}). Nothing was signed.")


# ---------- tiny CBOR reader: just enough for a COSE Ed25519 public key ----------
def _cbor(data, i=0):
    ib = data[i]; major, info = ib >> 5, ib & 31; i += 1
    if info < 24:
        val = info
    elif info in (24, 25, 26, 27):
        n = 1 << (info - 24)
        val = int.from_bytes(data[i:i + n], "big"); i += n
    else:
        raise ValueError("unsupported CBOR")
    if major == 0:
        return val, i
    if major == 1:
        return -1 - val, i
    if major in (2, 3):
        v = data[i:i + val]
        return (v if major == 2 else v.decode("utf-8")), i + val
    if major == 4:
        out = []
        for _ in range(val):
            x, i = _cbor(data, i); out.append(x)
        return out, i
    if major == 5:
        out = {}
        for _ in range(val):
            k, i = _cbor(data, i); v, i = _cbor(data, i); out[k] = v
        return out, i
    raise ValueError("unsupported CBOR")


def ed25519_pub_from_auth_data(ad):
    """authenticatorData with attested credential data -> (credential id, 32-byte Ed25519 key)."""
    if len(ad) < 55 or not ad[32] & 0x40:
        raise SystemExit("the key returned no credential data")
    i = 37 + 16                                   # rpIdHash, flags, counter, AAGUID
    n = int.from_bytes(ad[i:i + 2], "big"); i += 2
    cred_id = ad[i:i + n]; i += n
    cose, _ = _cbor(ad, i)
    if not (isinstance(cose, dict) and cose.get(1) == 1 and cose.get(3) == COSE_EDDSA and cose.get(-1) == 6
            and isinstance(cose.get(-2), bytes) and len(cose[-2]) == 32):
        raise SystemExit("the key did not make an Ed25519 credential (the referee needs Ed25519). "
                         "Check the key is a YubiKey 5 with firmware 5.2 or later.")
    return cred_id, cose[-2]


def cmd_check(_):
    dll = _api()
    print(json.dumps({"webauthn_api_version": int(dll.WebAuthNGetApiVersionNumber())}))


def cmd_register(a):
    dll = _api()
    rp = RP_INFO(1, a.rp, "Referee", None)
    uid = hashlib.sha256(("human_sign_off|" + a.rp).encode()).digest()
    uid_buf, uid_p = _buf(uid)
    user = USER_INFO(1, len(uid), uid_p, a.name, None, a.name)
    param = COSE_PARAM(1, "public-key", COSE_EDDSA)
    params = COSE_PARAMS(1, ctypes.pointer(param))
    import secrets
    cdj = json.dumps({"type": "webauthn.create", "challenge": b64url(secrets.token_bytes(32)),
                      "origin": "https://" + a.rp}, separators=(",", ":")).encode()
    cdj_buf, cdj_p = _buf(cdj)
    cd = CLIENT_DATA(1, len(cdj), cdj_p, "SHA-256")
    opts = MAKE_CRED_OPTIONS(1, 60000, CREDENTIALS(0, None), EXTENSIONS(0, None), ATTACH_CROSS_PLATFORM,
                             False, UV_REQUIRED if a.require_pin else UV_PREFERRED, ATTEST_DIRECT, 0)
    out = ctypes.POINTER(ATTESTATION)()
    print("Touch your security key...", file=sys.stderr)
    hr = dll.WebAuthNAuthenticatorMakeCredential(_hwnd(), ctypes.byref(rp), ctypes.byref(user), ctypes.byref(params),
                                                 ctypes.byref(cd), ctypes.byref(opts), ctypes.byref(out))
    if hr != 0:
        _fail(dll, hr, "registration")
    try:
        ad = _bytes(out.contents.pbAuthenticatorData, out.contents.cbAuthenticatorData)
        att_obj = _bytes(out.contents.pbAttestationObject, out.contents.cbAttestationObject)
        fmt = out.contents.pwszFormatType or ""
    finally:
        dll.WebAuthNFreeCredentialAttestation(out)
    cred_id, pub = ed25519_pub_from_auth_data(ad)
    if fmt != "packed" or not att_obj:
        raise SystemExit(f"the key gave no factory attestation (format {fmt!r}); the referee needs it. Nothing was saved.")
    actor = {"kind": "human", "vendor": "human", "role": "human_sign_off", "signer": "webauthn",
             "rp_id": a.rp, "cred_id": cred_id.hex(), "pub_hex": pub.hex(),
             "attestation": att_obj.hex(), "client_data": cdj.hex()}
    if a.require_pin:
        actor["require_uv"] = True
    print(json.dumps(actor, indent=1))


def _tap(dll, actor, msg, show):
    """One touch: signs sha256(msg) as the WebAuthn challenge. Returns the 'ad:cdj:sig' hex parts."""
    rp_id = actor["rp_id"]
    cdj = json.dumps({"type": "webauthn.get", "challenge": b64url(hashlib.sha256(msg).digest()),
                      "origin": "https://" + rp_id, "crossOrigin": False}, separators=(",", ":")).encode()
    cdj_buf, cdj_p = _buf(cdj)
    cd = CLIENT_DATA(1, len(cdj), cdj_p, "SHA-256")
    cid = bytes.fromhex(actor["cred_id"])
    cid_buf, cid_p = _buf(cid)
    cred = CREDENTIAL(1, len(cid), cid_p, "public-key")
    uv = UV_REQUIRED if actor.get("require_uv") else UV_DISCOURAGED
    opts = GET_ASSERTION_OPTIONS(1, 60000, CREDENTIALS(1, ctypes.pointer(cred)), EXTENSIONS(0, None),
                                 ATTACH_CROSS_PLATFORM, uv, 0)
    out = ctypes.POINTER(ASSERTION)()
    print("Check what you are signing, then touch your security key:", file=sys.stderr)
    print(show, file=sys.stderr)
    hr = dll.WebAuthNAuthenticatorGetAssertion(_hwnd(), rp_id, ctypes.byref(cd), ctypes.byref(opts), ctypes.byref(out))
    if hr != 0:
        _fail(dll, hr, "signing")
    try:
        ad = _bytes(out.contents.pbAuthenticatorData, out.contents.cbAuthenticatorData)
        sig = _bytes(out.contents.pbSignature, out.contents.cbSignature)
    finally:
        dll.WebAuthNFreeAssertion(out)
    if len(sig) != 64:
        raise SystemExit("the key did not return an Ed25519 signature")
    return ad.hex() + ":" + cdj.hex() + ":" + sig.hex()


def cmd_sign(a):
    dll = _api()
    actor = json.load(open(a.actor_file, encoding="utf-8"))
    payload = json.load(open(a.payload, encoding="utf-8"))
    if not isinstance(payload, dict) or "install" in payload:
        raise SystemExit("payload must be the record's signed fields only (the install id is added here)")
    full = dict(payload, install=a.install)
    print("wa1:" + _tap(dll, actor, canon(full).encode(), canon(full)))


def cmd_sign_batch(a):
    dll = _api()
    actor = json.load(open(a.actor_file, encoding="utf-8"))
    items = json.load(open(a.items, encoding="utf-8"))
    if not (isinstance(items, list) and 1 <= len(items) <= 50 and all(isinstance(i, dict) for i in items)):
        raise SystemExit("items must be a list of 1 to 50 approval records")
    msg = canon({"kind": "approval_batch", "install": a.install, "items": items}).encode()
    show = f"install {a.install}, {len(items)} approval(s):\n" + "\n".join(canon(i) for i in items)
    print("wab1:" + msg.hex() + ":" + _tap(dll, actor, msg, show))


def main():
    p = argparse.ArgumentParser(description="Human Sign-Off with a security key")
    s = p.add_subparsers(dest="cmd", required=True)
    s.add_parser("check")
    r = s.add_parser("register")
    r.add_argument("--rp", default="referee.local")
    r.add_argument("--name", default="Human Sign-Off")
    r.add_argument("--require-pin", action="store_true", help="the referee will demand the key's PIN on every approval")
    g = s.add_parser("sign")
    g.add_argument("--actor-file", required=True)
    g.add_argument("--install", required=True)
    g.add_argument("--payload", required=True)
    b = s.add_parser("sign-batch")
    b.add_argument("--actor-file", required=True)
    b.add_argument("--install", required=True)
    b.add_argument("--items", required=True)
    a = p.parse_args()
    {"check": cmd_check, "register": cmd_register, "sign": cmd_sign, "sign-batch": cmd_sign_batch}[a.cmd](a)


if __name__ == "__main__":
    main()
