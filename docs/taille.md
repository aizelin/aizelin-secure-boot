# Mesure de taille (jalon 0) · Size measurement

**Français.** `tools/size/ed25519_verify.c` : vérificateur Ed25519 compact, non prouvé, style TweetNaCl, avec SHA-512 (essai sur l'hôte : signature RFC 8032 TEST 2 acceptée, message modifié refusé). Compilé par `riscv64-unknown-elf-gcc -march=rv32im -mabi=ilp32` (`bash tools/size/run.sh`) :

| Option | Code + constantes (octets) |
|---|---|
| `-Os` | 8 260 |
| `-O2` | 9 748 |

Limites : pas de contrôle S < ℓ ni de cofacteur ; pile non mesurée (SHA-512 : 256 + 640 octets de tampons, points : 8 × 16 × 8 octets par point) ; pas de table précalculée du point de base ; vitesse non mesurée. Ce n'est qu'un ordre de grandeur : le code bedrock2 prouvé sera différent.

**English.** `tools/size/ed25519_verify.c`: compact, unproved TweetNaCl-style Ed25519 verifier with SHA-512 (host test: RFC 8032 TEST 2 signature accepted, altered message rejected). Built with `riscv64-unknown-elf-gcc -march=rv32im -mabi=ilp32` (`bash tools/size/run.sh`): 8,260 bytes of code and constants at `-Os`, 9,748 at `-O2`. Not measured: stack, speed. No S < ℓ check, no cofactor. Order of magnitude only.

## SHA-512 en bedrock2 (jalon 2) · SHA-512 in bedrock2 (milestone 2)
**Français.** Code compilé par `compile` de bedrock2 (compilateur prouvé, RV32IM) : `proofs/Sha512Size.v`. `sha512` + `compress` + pas + `put_be32`, `be32`, `pad_step`, `copy_out` : 1 119 instructions = 4 476 octets, pile requise 69 mots ; constantes K (640 octets) en données lues par l'appelant, hors de ce total. `compress` et ses pas seuls : 854 instructions = 3 416 octets (avant ajout de `sha512`).
**English.** Compiled by bedrock2's proved compiler (RV32IM): 1,119 instructions = 4,476 bytes for all of SHA-512, required stack 69 words; the 640-byte K table is caller data, not counted.
