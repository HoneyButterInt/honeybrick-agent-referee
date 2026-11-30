"""
Ed25519 signatures, pure Python standard library (RFC 8032, section 6 reference).

Adapted from the example code in RFC 8032 ("Edwards-Curve Digital Signature
Algorithm (EdDSA)", S. Josefsson and I. Liusvaara, January 2017), section 6.
That code carries this notice, kept here as its licence requires:

  Copyright (c) 2017 IETF Trust and the persons identified as authors of the
  code. All rights reserved.

  Redistribution and use in source and binary forms, with or without
  modification, is permitted pursuant to, and subject to the license terms
  contained in, the Revised BSD License set forth in Section 4.c of the IETF
  Trust's Legal Provisions Relating to IETF Documents
  (https://trustee.ietf.org/license-info).

Changes in this copy (c) 2026 Honey Brick Studios, under the same terms.
v0.3: rejects low-order public keys (incl. the identity) and reduces x^2 mod p before the zero test.
Used so the referee only ever holds PUBLIC keys: a person's private key never
has to sit on the PC the agents use. Slow but fine for a few hundred signatures.
"""
import hashlib

p = 2**255 - 19
q = 2**252 + 27742317777372353535851937790883648493


def _inv(x):
    return pow(x, p - 2, p)


d = -121665 * _inv(121666) % p
_SQRT_M1 = pow(2, (p - 1) // 4, p)


def _sha512(b):
    return hashlib.sha512(b).digest()


def _add(P, Q):
    A = (P[1] - P[0]) * (Q[1] - Q[0]) % p
    B = (P[1] + P[0]) * (Q[1] + Q[0]) % p
    C = 2 * P[3] * Q[3] * d % p
    D = 2 * P[2] * Q[2] % p
    E, F, G, H = B - A, D - C, D + C, B + A
    return (E * F, G * H, F * G, E * H)


def _mul(s, P):
    Q = (0, 1, 1, 0)
    while s > 0:
        if s & 1:
            Q = _add(Q, P)
        P = _add(P, P)
        s >>= 1
    return Q


def _equal(P, Q):
    if (P[0] * Q[2] - Q[0] * P[2]) % p != 0:
        return False
    if (P[1] * Q[2] - Q[1] * P[2]) % p != 0:
        return False
    return True


def _recover_x(y, sign):
    if y >= p:
        return None
    x2 = (y * y - 1) * _inv(d * y * y + 1) % p     # v0.3: reduce BEFORE the zero test
    if x2 == 0:
        return None if sign else 0
    x = pow(x2, (p + 3) // 8, p)
    if (x * x - x2) % p != 0:
        x = x * _SQRT_M1 % p
    if (x * x - x2) % p != 0:
        return None
    if (x & 1) != sign:
        x = p - x
    return x


_gy = 4 * _inv(5) % p
_gx = _recover_x(_gy, 0)
G = (_gx, _gy, 1, _gx * _gy % p)


def _compress(P):
    zi = _inv(P[2])
    x, y = P[0] * zi % p, P[1] * zi % p
    return int.to_bytes(y | ((x & 1) << 255), 32, "little")


def _decompress(s):
    if len(s) != 32:
        return None
    y = int.from_bytes(s, "little")
    sign = y >> 255
    y &= (1 << 255) - 1
    x = _recover_x(y, sign)
    if x is None:
        return None
    return (x, y, 1, x * y % p)


def _expand(secret):
    if len(secret) != 32:
        raise ValueError("secret must be 32 bytes")
    h = _sha512(secret)
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    return a, h[32:]


def public_key(secret):
    a, _ = _expand(secret)
    return _compress(_mul(a, G))


_IDENT = (0, 1, 1, 0)


def is_small_order(P):
    """True for the identity and the other 7 low-order points. A public key like
    that lets a signature verify without anyone holding a private key."""
    return _equal(_mul(8, P), _IDENT)


def public_key_ok(public):
    """A usable public key: 32 bytes, decodes to a curve point, not the identity, and in the
    prime-order subgroup (q*A = identity). A point with a hidden low-order part is refused:
    otherwise two different-looking keys could hide one signing identity."""
    if not isinstance(public, (bytes, bytearray)) or len(public) != 32:
        return False
    A = _decompress(bytes(public))
    return A is not None and not is_small_order(A) and _equal(_mul(q, A), _IDENT)


def _hq(b):
    return int.from_bytes(_sha512(b), "little") % q


def sign(secret, msg):
    a, prefix = _expand(secret)
    A = _compress(_mul(a, G))
    r = _hq(prefix + msg)
    Rs = _compress(_mul(r, G))
    s = (r + _hq(Rs + A + msg) * a) % q
    return Rs + int.to_bytes(s, 32, "little")


def verify(public, msg, sig):
    try:
        if len(public) != 32 or len(sig) != 64:
            return False
        A = _decompress(public)
        R = _decompress(sig[:32])
        if A is None or R is None:
            return False
        if is_small_order(A):          # v0.3: refuse the identity / low-order keys
            return False
        s = int.from_bytes(sig[32:], "little")
        if s >= q:
            return False
        h = _hq(sig[:32] + public + msg)
        return _equal(_mul(s, G), _add(R, _mul(h, A)))
    except Exception:
        return False
