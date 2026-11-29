#!/usr/bin/env python3
"""Vecteurs pour aead_open : RFC 8439 2.8.2 (tag valide) et tirages aleatoires (graine fixe) valides, puis les memes avec un tag, un chiffre,
une AAD ou une cle alteres (rejet attendu). References : bibliotheque `cryptography`.
Une ligne : cle nonce aad chiffre tag clair ok  (hex ; "-" = vide ; ok = 1 si le tag est valide ; clair "-" si rejet)."""
import random
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
h = lambda b: b.hex() if b else "-"
def line(k, n, a, ct, tag, expect):
    try:
        pt = ChaCha20Poly1305(k).decrypt(n, ct + tag, a); ok = 1
    except Exception:
        pt = b""; ok = 0
    assert ok == expect
    return " ".join([h(k), h(n), h(a), h(ct), h(tag), h(pt) if ok else "-", str(ok)])
def flip(b, rnd):
    i = rnd.randrange(len(b)); return b[:i] + bytes([b[i] ^ (1 << rnd.randrange(8))]) + b[i+1:]
k = bytes(range(0x80, 0xa0)); n = bytes.fromhex("070000004041424344454647"); a = bytes.fromhex("50515253c0c1c2c3c4c5c6c7")
m = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."
c = ChaCha20Poly1305(k).encrypt(n, m, a); ct, tag = c[:-16], c[-16:]
assert tag.hex() == "1ae10b594f09e26a7e902ecbd0600691"
print(line(k, n, a, ct, tag, 1))
rnd = random.Random(8439)
for L in list(range(0, 70)) + [127, 128, 129, 191, 192, 193, 255, 256, 1000]:
    for A in (0, 1, 15, 16, 17, 33):
        k = rnd.randbytes(32); n = rnd.randbytes(12); a = rnd.randbytes(A); m = rnd.randbytes(L)
        c = ChaCha20Poly1305(k).encrypt(n, m, a); ct, tag = c[:-16], c[-16:]
        print(line(k, n, a, ct, tag, 1))
        print(line(k, n, a, ct, flip(tag, rnd), 0))
        if L: print(line(k, n, a, flip(ct, rnd), tag, 0))
        if A: print(line(k, n, flip(a, rnd), ct, tag, 0))
        print(line(flip(k, rnd), n, a, ct, tag, 0))
