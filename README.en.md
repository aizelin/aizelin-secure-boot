# aizelin-secure-boot

[Français](README.md) · **English**

Aizelin project 6: Ed25519 secure boot. Scoping: `RISC-V/docs/secure-boot-cadrage.md` (Aizelin repository).

## Status (milestones 0–1)
- `spec/Sha512.v`: SHA-512 (FIPS 180-4), constants computed from their definition, executable with `vm_compute`.
- `spec/Ed25519.v`: Ed25519 (RFC 8032 §5.1): public key, signing, `verify` (cofactored) and `verify_strict` (cofactorless).
- `spec/TestSha512.v`: "abc", empty message, 896-bit message, constants `H0` and `K`.
- `spec/TestEd25519.v`: RFC 8032 §7.1 (TEST 1, 2, 3, SHA(abc)): public key, signature and `verify`; base point; rejections (message, R, S, key, S ≥ ℓ, S + ℓ, length).
- No axiom: no proof, only `vm_compute` computations.

## Build
In WSL, opam switch `riscv-verified` (Rocq 9.2.0): `bash scripts/build.sh` (under `scripts/rocq-guard.py`).

## Remaining
Milestones 2–8 of the scoping: SHA-512 then Ed25519 in bedrock2 and proofs, stage 0, composition with `KReset.system_from_reset`.
Outside the default build (`bash scripts/build-long.sh`): million-`a` message (PASS, 68 min) and RFC 8032 TEST 1024 (public key, signature, `verify`, `verify_strict`: PASS; data in `spec/vectors/`).

Milestone 0: `AIZELIN_TAG` (v0.5-t9-abi), `env/versions.env`, `deps/README.md` (submodules not added), `.github/workflows/spec.yml` (written, not pushed), size measurement: [docs/taille.md](docs/taille.md) (≈ 8.3 KiB on RV32IM).

## Milestone 3: GF(2^255-19) field
Field arithmetic in bedrock2 (32-bit, RV32IM), output of [fiat-crypto](https://github.com/mit-plv/fiat-crypto) (MIT, Apache 2.0, BSD-1 licences; commit in `env/versions.env`), linked to `spec/Ed25519.v`: `add`, `sub`, `mul`, `square`, `carry_add`, `carry_sub`, `from_bytes`, `to_bytes`, `inv`; nine theorems with no axiom at all (`proofs/Field25519*.v`); RV32IM code: 18,600 bytes; 1,152 checks on RFC 8032 values replayed on the compiled image, 0 failures. Details, limits and reproduction (`scripts/build-field.sh`): [docs/field25519.md](docs/field25519.md).
