# Milestone 4 — status (2026-11-29): closed

Branch `jalon4`; single build `scripts/build-j4.sh` (fiat-crypto's bedrock2 tree, `~/sb4/fiat` on the build machine; SHA-512, field and Ed25519 compiled together). No `Admitted` and no `Axiom` in `proofs/Ed25519*.v`, `proofs/Sc25519.v`, `spec/`.

Proved: `Sc25519` (reduction mod ℓ), `Ed25519Point`/`PointZ`, `Ed25519Smul`/`SmulLoop` (`ge_smul_ok`), `Ed25519DecodeY` (`ge_decode_y_ok`), `Ed25519Recover` (`ge_recover_x_ok`), `Ed25519Decode` (`ge_decode_ok`). `Print Assumptions`: *Closed under the global context* for all of them. Size: 7,282 instructions = 29,128 bytes, stack 348 words (`proofs/Ed25519J4Size.v`); 153 vector checks replayed on the compiled image (`tools/ed25519/run-tests.sh`), 0 failures.

The French file `jalon4-etat.md` has the full detail, fixes and pitfalls (Rocq 9.2: `lia` in loaded bedrock2 contexts, `reflexivity` after `rewrite` leaving an unreduced `if`, REPL interrupt by `kill -INT`).

**Fresh-clone check (2026-12-01): PASS.** Fresh clone of `main` d4b351b, `scripts/build-j4.sh` under `rocq-guard.py` (about 85 min): no `Admitted`, `PASS`, 0 failures, 21 *Closed under the global context*, size `(7282, 348)`; `tools/ed25519/run-tests.sh` replays 153 checks with 0 failures on the compiled image (max RV32IM instructions per call: `ge_decode` 1,446,172, `ge_smul` 8,105,536, `sc_reduce(64)` 201,539, `sc_reduce(32)` 100,176); vector file `md5` `2ce8587c11f419e42be50048d4688390`.
