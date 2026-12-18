# aizelin-secure-boot

[Français](README.fr.md) · **English**

Aizelin project 6: Ed25519 secure boot. Scoping: `RISC-V/docs/secure-boot-bedrock2-cadrage.md` (Aizelin repository).

## Status (milestones 0–1; milestone 2: SHA-512 in bedrock2, full `sha512` correctness proved)
- `spec/Sha512.v`: SHA-512 (FIPS 180-4), constants computed from their definition, executable with `vm_compute`.
- `spec/Ed25519.v`: Ed25519 (RFC 8032 §5.1): public key, signing, `verify` (cofactored) and `verify_strict` (cofactorless).
- `spec/TestSha512.v`: "abc", empty message, 896-bit message, constants `H0` and `K`.
- `spec/TestEd25519.v`: RFC 8032 §7.1 (TEST 1, 2, 3, SHA(abc)): public key, signature and `verify`; base point; rejections (message, R, S, key, S ≥ ℓ, S + ℓ, length).
- No axiom: no proof, only `vm_compute` computations.

## Milestone 2: SHA-512 in bedrock2 (RV32IM)
- `src/verify/Sha512Code.v`: `compress` (one block), `sha512` (padding, blocks, output) and their steps (`add64`, Σ/σ, `round_step`, `sched_step`, …). A 64-bit word is a (high, low) pair of 32-bit words; loop bodies are function calls.
- Proved (Qed, `Print Assumptions`: "Closed under the global context", no axiom), with bedrock2's leakage semantics (the kernel's): 64-bit sum, Σ0, Σ1, σ0, σ1 (`proofs/Sha512Prims.v`, `Sha512Bits.v`), `be32` (`Sha512Block.v`), `blk_step`, `sched_step`, `round_step`, `copy_step`, `fold_step` (`Sha512Steps/Sched/Round/Fold.v`) and **`compress`** (`Sha512Compress.v`): `vals hs' = Sha512.compress (vals hs) (block bytes)` given the K constants in memory (`vals ks = Sha512.K`); counter-loop rule in `Sha512Loop.v`.
- Also proved: `put_be32`, `pad_step`, `copy_out` (`Sha512Tail.v`) and the full **`sha512`** (`Sha512Main.v`): for a message of `len` bytes in memory (`len` < 2^32), the 64 bytes written are `Sha512.sha512` of that message; padding and blocks of `spec/Sha512.v` are matched in `Sha512Pad.v` (`foldc`, `Tail`). Assumptions: K in memory (`vals ks = Sha512.K`), disjoint buffers of given sizes (640 + 64 + 64 + 256 bytes). Test: `bash tools/sha512-test/run.sh` runs the emitted C (`src/verify/sha512.gen.c`) on RV32IM under QEMU on 304 messages (0–300, 1,000, 4,096, one million `a`) against `hashlib`: identical.
- Size compiled by the proved compiler (`proofs/Sha512Size.v`): 1,119 instructions = **4,476 bytes** for all the code (`sha512` + `compress` + steps), plus 640 bytes of K constants (data read at `kp`), against a 4 KiB target; required stack 69 words; caller buffers: 640 + 64 + 64 + 256 bytes.
- Build: `B=<directory of an already-built bedrock2> bash scripts/build-sha512.sh` (the command fails without `B`). In a fresh clone, `bash scripts/build-j4.sh` recompiles the SHA-512 files anyway.

## Build
In WSL, opam switch `riscv-verified` (Rocq 9.2.0): `bash scripts/build.sh` (under `scripts/rocq-guard.py`).

## Remaining
Milestones 0–5 closed. Remaining: milestones 6–8: stage 0, composition with `KReset.system_from_reset`, co-simulation.
Outside the default build (`bash scripts/build-long.sh`): million-`a` message (PASS, 68 min) and RFC 8032 TEST 1024 (public key, signature, `verify`, `verify_strict`: PASS; data in `spec/vectors/`).

Milestone 0: `AIZELIN_TAG` (v0.5-t9-abi), `env/versions.env`, `deps/README.md` (submodules not added), `.github/workflows/spec.yml` (CI: runs `scripts/build.sh` in the Rocq container used by bedrock2's CI), size measurement: [docs/taille.md](docs/taille.md) (≈ 8.3 KiB on RV32IM).

## Milestone 3: GF(2^255-19) field
Field arithmetic in bedrock2 (32-bit, RV32IM), output of [fiat-crypto](https://github.com/mit-plv/fiat-crypto) (MIT, Apache 2.0, BSD-1 licences; commit in `env/versions.env`), linked to `spec/Ed25519.v`: `add`, `sub`, `mul`, `square`, `carry_add`, `carry_sub`, `from_bytes`, `to_bytes`, `inv`; nine theorems with no axiom at all (`proofs/Field25519*.v`); RV32IM code: 18,600 bytes; 1,152 checks on RFC 8032 values replayed on the compiled image, 0 failures. Details, limits and reproduction (`scripts/build-field.sh`): [docs/field25519.md](docs/field25519.md).

## Milestone 4: Edwards points, decoding, reduction mod ℓ
In bedrock2 (32-bit, RV32IM), linked to `spec/Ed25519.v`: point addition and doubling, scalar multiplication `ge_smul`, y-coordinate decoding `ge_decode_y`, x-coordinate recovery `ge_recover_x`, point decoding `ge_decode`, reduction modulo ℓ `sc_reduce` (`proofs/Ed25519*.v`, `proofs/Sc25519.v`), all proved (`ge_recover_x_ok`, `ge_decode_ok`, `ge_smul_ok`), with no `Admitted` and no axiom. A single bedrock2 tree (fiat-crypto's) for SHA-512, the field and Ed25519: `scripts/build-j4.sh`. RV32IM code for everything: 7,282 instructions = 29,128 bytes (SHA-512 4,476, field 19,248, milestone 4 5,404), stack 348 words; 153 vector checks replayed on the compiled image (`tools/ed25519/run-tests.sh`), 0 failures; `ge_decode` ≈ 1.45 M instructions, `ge_smul` ≈ 8.1 M. Exact state, fixes and pitfalls: [docs/jalon4-etat.en.md](docs/jalon4-etat.en.md).

## Milestone 5: full `verify`
`ed25519_verify(pbuf, len, pS, pC, pW)` in bedrock2 (RFC 8032 §5.1.7, cofactored equation, `R ‖ A ‖ M` buffer): S < ℓ check (`sc_check`), decoding of A and R, SHA-512 then reduction mod ℓ, two scalar multiplications, three doublings on each side, projective equality. Proved against `Ed25519.verify` (`ed25519_verify_correct`), then over a concrete table of 55 functions **with no callee hypothesis** (`ed25519_verify_closed`, `proofs/Ed25519Closed.v`), with no `Admitted` and no axiom (`Print Assumptions`: "Closed under the global context"). The `Boot0*` theorems of this milestone (first-stage chaining), however, depend on `functional_extensionality_dep` and `propositional_extensionality`, inherited from riscv-coq. RV32IM code of the table: 7,323 instructions = 29,292 bytes (milestone 6a: −467 instructions = −1,868 bytes of dead code, `fe25519_carry_add` and `fe25519_carry_sub`; 7,790 and 31,160 at milestone 5), stack 382 words, per-function detail in [docs/taille.md](docs/taille.md) and [docs/taille-j5.md](docs/taille-j5.md). Cross tests: 760 vectors (RFC 8032, signatures corrupted in the message, R, S including S ≥ ℓ, and the key; small-order points) replayed on the compiled image against `Ed25519.verify` extracted to OCaml (`tools/ed25519/run-tests-j5.sh`), 0 mismatches, memory and stack as specified; 9.0 to 17.9 M instructions per verification. State, method and pitfalls: [docs/jalon5-plan.md](docs/jalon5-plan.md).

## ChaCha20-Poly1305 (RFC 8439)
`aead_seal` and `aead_open` in bedrock2 (RV32IM), proved against `spec/Poly1305.v` (`seal_ok`, `open_ok`, no axiom); opening compares tags without data-dependent branches and decrypts only if the tag is valid. RV32IM code: 9,792 bytes, stack 128 words; 475 sealing and 2,286 opening vectors replayed on the image, 0 mismatches. Details and reproduction (`scripts/build-chacha.sh`): [docs/chacha-cadrage.en.md](docs/chacha-cadrage.en.md).

## Licence

[Apache License 2.0](LICENSE): free use, including commercial; patent licence included. CompCert remains under its own licence (INRIA: non-commercial use; commercial use: AbsInt licence); it is neither included nor redistributed here (submodule: a commit pointer only).
