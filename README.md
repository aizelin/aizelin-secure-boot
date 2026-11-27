# aizelin-secure-boot

**Français** · [English](README.en.md)

Projet 6 d'Aizelin : démarrage sécurisé Ed25519. Cadrage : `RISC-V/docs/secure-boot-cadrage.md` (dépôt Aizelin).

## État (jalons 0–1)
- `spec/Sha512.v` : SHA-512 (FIPS 180-4), constantes calculées depuis leur définition, exécutable par `vm_compute`.
- `spec/Ed25519.v` : Ed25519 (RFC 8032 §5.1) : clé publique, signature, `verify` (avec cofacteur) et `verify_strict` (sans).
- `spec/TestSha512.v` : « abc », message vide, message de 896 bits, constantes `H0` et `K`.
- `spec/TestEd25519.v` : RFC 8032 §7.1 (TEST 1, 2, 3, SHA(abc)) : clé publique, signature et `verify` ; point de base ; refus (message, R, S, clé, S ≥ ℓ, S + ℓ, longueur).
- Aucun axiome : pas de preuve, uniquement des calculs `vm_compute`.

## Compilation
Dans WSL, switch opam `riscv-verified` (Rocq 9.2.0) : `bash scripts/build.sh` (sous `scripts/rocq-guard.py`).

## Reste
Jalons 2–8 du cadrage : SHA-512 puis Ed25519 en bedrock2 et preuves, étage 0, composition avec `KReset.system_from_reset`.
Hors build par défaut : un million de `a` (`bash scripts/build-long.sh`, plus de 30 min, résultat non établi à ce commit). Non couvert : TEST 1024 de la RFC (message de 1 023 octets non disponible sans téléchargement).

Jalon 0 : `AIZELIN_TAG` (v0.5-t9-abi), `env/versions.env`, `deps/README.md` (sous-modules non ajoutés), `.github/workflows/spec.yml` (écrit, non poussé), mesure de taille : [docs/taille.md](docs/taille.md) (≈ 8,3 Kio en RV32IM).
