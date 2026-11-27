# Référence indépendante (hashlib) des mêmes messages que harness.c.
import hashlib
x = 12345
msg = bytearray()
for i in range(4096):
    x = (x * 1103515245 + 12345) & 0xFFFFFFFF
    msg.append((x >> 16) & 0xFF)
for n in list(range(0, 301)) + [1000, 4096]:
    print(n, hashlib.sha512(bytes(msg[:n])).hexdigest())
print(1000000, hashlib.sha512(b'a' * 1000000).hexdigest())
