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
Hors build par défaut (`bash scripts/build-long.sh`) : un million de `a` (PASS, 68 min) et RFC 8032 TEST 1024 (clé publique, signature, `verify`, `verify_strict` : PASS ; données dans `spec/vectors/`).

Jalon 0 : `AIZELIN_TAG` (v0.5-t9-abi), `env/versions.env`, `deps/README.md` (sous-modules non ajoutés), `.github/workflows/spec.yml` (écrit, non poussé), mesure de taille : [docs/taille.md](docs/taille.md) (≈ 8,3 Kio en RV32IM).

## Jalon 3 : corps GF(2^255-19)
Arithmétique du corps en bedrock2 (32 bits, RV32IM), sortie de [fiat-crypto](https://github.com/mit-plv/fiat-crypto) (licences MIT, Apache 2.0, BSD-1 ; commit dans `env/versions.env`), reliée à `spec/Ed25519.v` : `add`, `sub`, `mul`, `square`, `carry_add`, `carry_sub`, `from_bytes`, `to_bytes`, `inv` ; neuf théorèmes sans aucun axiome (`proofs/Field25519*.v`) ; code RV32IM : 18 600 octets ; 1 152 contrôles sur des valeurs de la RFC 8032 rejoués sur l'image compilée, 0 échec. Détail, limites et reproduction (`scripts/build-field.sh`) : [docs/field25519.md](docs/field25519.md).
