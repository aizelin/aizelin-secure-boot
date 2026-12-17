# ChaCha20-Poly1305 (RFC 8439) proved in bedrock2 for RV32IM: scoping

## Scope
`AEAD_CHACHA20_POLY1305` (RFC 8439 §2.8): 32-byte key, 12-byte nonce, AAD and message of any length, 16-byte tag. A bedrock2 program
compiled to RV32IM and proved against a Rocq specification (`spec/`), with the conventions of milestones 2 and 3: specification over
lists of `Z`, vectors replayed by `vm_compute`, `Print Assumptions` axiom-free, measured RV32IM image.

## Rocq specification
- `spec/ChaCha20.v` (milestone 0, done): quarter round, double round, 64-byte block, stream encryption, words as `Z` modulo 2^32.
- `spec/TestChaCha20.v`: three RFC vectors, passing under `vm_compute` (Rocq 9.2.0):
  - §2.1.1 quarter round (`11111111 01020304 9b8d6f43 01234567` → `ea2a92f4 cb1cf8ce 4581472e 5881c4bb`);
  - §2.3.2 block (key `00..1f`, nonce `000000090000004a00000000`, counter 1);
  - §2.4.2 encryption of the "Ladies and Gentlemen…" text (114 bytes); plus involution on a prefix.
- To write (milestone 1): `spec/Poly1305.v` (clamping of `r`, loop `acc = (acc + block‖0x01) * r mod 2^130-5`, tag = `acc + s mod 2^128`),
  `spec/ChaChaPoly.v` (one-time key = counter-0 block, padding to 16, 8-byte little-endian lengths, open = recompute tag then compare).
  Vectors to replay: §2.5.2 (Poly1305, message "Cryptographic Forum Research Group", tag `a8061dc1305136c6c22b8baf0c0127a9`),
  §2.6.2 (one-time key), §2.8.2 (AEAD), appendix A.5 (decryption).
- Security property stated in the specification: `open (seal …) = Some m`, and `open` returns `None` when the tag differs (all 16 bytes compared).

## Proof route
On the pinned fiat-crypto tree (`f7f2d53`, already used by milestone 3, on the build machine `~/ext/dl/fiat-crypto`):

| Piece | In `src/Bedrock/End2End` | State |
|---|---|---|
| ChaCha20 block in bedrock2 | `RupicolaCrypto/ChaCha20.v` (1,933 lines, `chacha20_block_body_correct`, `Print Assumptions` commented out) | proved against `RupicolaCrypto/Spec.v`; compiled (1 min 42 s), `Print Assumptions`: closed under the global context; counter fixed to 0 |
| ChaCha20-Poly1305 specification | `RupicolaCrypto/Spec.v` (`chacha20poly1305_aead_encrypt`) | specification only; equivalence of its `poly1305` with the `Z` form is a TODO in the file |
| 2^130-5 field in bedrock2 | `Poly1305/Field1305.v` (`fe1305_`: from/to_bytes, add, sub, mul, square, carry) | field operations proved (5 limbs of 32 bits); compiled, `Print Assumptions` of from_bytes, to_bytes, mul, carry_add: closed under the global context |
| Poly1305 loop, full AEAD | absent | to do |

Route:
1. Reuse the fiat tree: compile `Field1305.v` and `RupicolaCrypto/ChaCha20.v` at the pinned revisions (`env/versions.env`), then link their
   specifications to `spec/` as `proofs/Field25519Bridge.v` does for the 25519 field.
2. Poly1305: write the loop in bedrock2 over `fe1305_*` (16-byte read, 2^128 bit, multiplication by `r`, carry propagation), prove it against
   `spec/Poly1305.v`; final reduction through `fe1305_to_bytes`, then addition of `s` modulo 2^128.
3. AEAD: program chaining block 0, encryption, Poly1305 over `AAD‖pad‖C‖pad‖lengths`, tag comparison without data-dependent branches;
   proof by composing the two specifications.
4. RV32IM compilation and vector replay on the image with the milestone-3 test interpreter.

## Estimated milestones (working days)
| Milestone | Content | Days |
|---|---|---|
| 0 | `spec/ChaCha20.v` + 3 vectors | done |
| 1a | `spec/Poly1305.v` (Poly1305 + AEAD seal/open), vectors §2.5.2, §2.8.2, altered tag rejected | done |
| 1b | compile `RupicolaCrypto/ChaCha20.v` in our tree; counter as an argument (`tools/patch_chacha20_ctr.py`); `Print Assumptions`: closed | done |
| 1c | bridges `proofs/ChaChaBridge.v` (block, any 32-bit counter), `proofs/ChaChaMain.v` (bedrock2 theorem `chacha20_block_aizelin`), `proofs/Poly1305Bridge.v` (`spec/Poly1305.v` = fiat `poly1305`): closed | done; multi-block stream: `proofs/ChaChaLists.v`, `AeadEnc.v` |
| 4 | bedrock2 Poly1305 loop and proof: `proofs/Poly1305Code.v` (`p1305_zero17`, `p1305_load_block`, `p1305_step`, `p1305_blocks`, `p1305_clamp`, `p1305_finish`, `p1305`), theorem `poly1305_full` against `spec/Poly1305.v`, closed under the global context; 2^130-5 field generic in `ext_spec` (`tools/gen_field1305.py`) | done |
| 5 | AEAD: `aead_seal` (block 0, 64-byte block encryption, MAC over `AAD‖pad‖C‖pad‖lengths`): `proofs/AeadCode.v`, `AeadLists.v`, `AeadMac.v`, `AeadLens.v`, `AeadEnc.v`, `AeadSeal.v` (`seal_ok` against `P.aead_seal`), closed under the global context | sealing and opening done: `aead_open` (recomputed tag, data-independent comparison by `p1305_ctcmp` in `AeadCmp.v`, decryption only if equal, output untouched otherwise), theorem `open_ok` in `AeadOpen.v` is `Qed`, closed under the global context; constant time stays outside the theorem (no branch or address depends on the tag, but it is not stated) |
| 6 | RV32IM: compilation, size, vectors on the image, reproduction script | done for sealing: Poly1305 alone (`proofs/Poly1305Size.v`) 1,522 instructions (6,088 bytes), stack 104 words; `proofs/AeadSize.v` compiles `aead_seal`, `aead_open` and their callees (ChaCha20 block, Poly1305) to 2,448 instructions (9,792 bytes), stack 128 words (`aead_open` included); `tools/aead/run-tests.sh` replays the §2.8.2 vector and 474 random cases (`cryptography` references) on that image: 475 vectors, 0 mismatches for sealing; opening: 2,286 vectors (RFC 8439 2.8.2, valid random cases, altered tag/ciphertext/AAD/key: 1,811 rejections, output untouched), 0 mismatches; `scripts/build-chacha.sh` replays everything |
| 7 | FR/EN docs, README | 1 |
| | Total | 22–30 |

## Risks
- `RupicolaCrypto/ChaCha20.v` depends on Rupicola and an FE310 semantics (`FE310CSemantics`): it may not compile as is at our revisions, or
  prove against a different memory model than milestone 3 (rewrite would add 5–8 days).
- The 2^128 bit of each block: `fe1305_from_bytes` reads 17 bytes, not 16; adapting it is the main risk (milestone 4).
- Arbitrary lengths: the loops over partial blocks (last block < 16 or < 64 bytes) double the proof cases.
- Tag comparison: constant time is not a property of the functional-correctness theorem; state it separately or list it as out of scope.
- Stack and code size: to measure at milestone 6 (the 2^130-5 field is smaller than 25519).
- Rocq: heavy builds on the build machine (`-j2`, `rocq-guard.py`); a 2,000-line Rupicola file may exceed the memory cap.

## State of the art
- **HACL\*** (F\*/Low\*): ChaCha20, Poly1305 and AEAD verified for memory safety, functional correctness and secret independence, extracted to C;
  vectorized variants. Trust chain: F\*, KaRaMeL, then an unverified C compiler.
- **EverCrypt/Vale**: ChaCha20-Poly1305 in verified assembly (x64) through Vale.
- **fiat-crypto**: generated and proved modular arithmetic, including 2^130-5; in the pinned commit, a ChaCha20 block proved in bedrock2 through
  Rupicola, but no proved Poly1305 loop or AEAD.
- **Jasmin/libjade** (EasyCrypt): ChaCha20-Poly1305 with correctness and constant-time proofs, x86-64 target.
- Aim here: the full AEAD proved down to an RV32IM image, on a processor that is itself proved (Aizelin stack), without a C compiler.
  No performance comparison is claimed.
