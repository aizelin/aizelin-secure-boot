#!/usr/bin/env python3
"""Vecteurs pour aead_seal : RFC 8439 2.8.2 puis tirages aleatoires (graine fixe), calcules par la bibliotheque `cryptography`.
Une ligne : cle nonce aad message chiffre tag (hex ; "-" = vide)."""
import random
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
h = lambda b: b.hex() if b else "-"
def line(k, n, a, m):
    ct = ChaCha20Poly1305(k).encrypt(n, m, a)
    return " ".join([h(k), h(n), h(a), h(m), h(ct[:-16]), h(ct[-16:])])
k = bytes(range(0x80, 0xa0)); n = bytes.fromhex("070000004041424344454647"); a = bytes.fromhex("50515253c0c1c2c3c4c5c6c7")
m = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."
rfc = line(k, n, a, m)
assert rfc.endswith("1ae10b594f09e26a7e902ecbd0600691") and "d31a8d34648e60db" in rfc  # tag et debut du chiffre du RFC
print(rfc)
rnd = random.Random(8439)
for L in list(range(0, 70)) + [127, 128, 129, 191, 192, 193, 255, 256, 1000]:
    for A in (0, 1, 15, 16, 17, 33):
        print(line(rnd.randbytes(32), rnd.randbytes(12), rnd.randbytes(A), rnd.randbytes(L)))
