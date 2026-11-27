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
Outside the default build: million-`a` message (`bash scripts/build-long.sh`, over 30 min, result not established at this commit). Not covered: RFC TEST 1024 (1,023-byte message unavailable without a download).

Milestone 0: `AIZELIN_TAG` (v0.5-t9-abi), `env/versions.env`, `deps/README.md` (submodules not added), `.github/workflows/spec.yml` (written, not pushed), size measurement: [docs/taille.md](docs/taille.md) (≈ 8.3 KiB on RV32IM).
