#!/bin/bash
# Jalon 1 : bloc ChaCha20 de fiat-crypto (bedrock2, compteur en argument) relie a spec/ChaCha20.v.
# Compile fiat-crypto (copie de travail), applique tools/patch_chacha20_ctr.py a RupicolaCrypto/ChaCha20.v, puis proofs/ChaChaBridge.v,
# proofs/ChaChaMain.v ; affiche les Print Assumptions.  Meme convention que scripts/build-field.sh (FIAT_SRC, WORK, FIAT_BUILT=1).
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$root/env/versions.env"
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH" TERM=dumb
FIAT_SRC="${FIAT_SRC:-$HOME/ext/dl/fiat-crypto}"
WORK="${WORK:-$HOME/sb3}"
mkdir -p "$WORK"
test "$(git -C "$FIAT_SRC" rev-parse HEAD)" = "$FIAT_CRYPTO_REV" || { echo "fiat-crypto n'est pas a $FIAT_CRYPTO_REV" >&2; exit 1; }
F="$WORK/fiat"
if [ "${FIAT_BUILT:-0}" != 1 ]; then
  rm -rf "$F"; rsync -a "$FIAT_SRC/" "$F/"
  cd "$F"
  find . \( -name '*.vo' -o -name '*.vos' -o -name '*.vok' -o -name '*.glob' \) -delete
  ( ulimit -v 14000000
    timeout 12000 make -j2 bedrock2 bedrock2-compiler rupicola ) 2>&1 | tee "$WORK/fiat-build-chacha.log" | tail -3
fi
FF="-Q $F/src Crypto -Q $F/rewriter/src/Rewriter Rewriter -I $F/rewriter/src/Rewriter/Util/plugins -Q $F/coqprime/src/Coqprime Coqprime -Q $F/rupicola/src/Rupicola Rupicola -Q $F/rupicola/bedrock2/bedrock2/src/bedrock2 bedrock2 -Q $F/rupicola/bedrock2/bedrock2/src/bedrock2Examples bedrock2Examples -Q $F/rupicola/bedrock2/compiler/src/compiler compiler -Q $F/rupicola/bedrock2/deps/riscv-coq/src/riscv riscv -Q $F/rupicola/bedrock2/deps/coqutil/src/coqutil coqutil"
B="$WORK/chacha"; rm -rf "$B"; mkdir -p "$B/proofs"
cp -r "$root/spec" "$B/"; cp "$root"/proofs/ChaCha*.v "$root"/proofs/Poly1305*.v "$root"/proofs/Aead*.v "$root"/proofs/ArrByte.v "$root"/proofs/PolyLoop.v "$B/proofs/"
cd "$B"
FJ="$FF -Q spec AizelinSB -Q proofs AizelinSBProofs"
rc() { echo "== $1"; ( ulimit -v 14000000; timeout 3000 rocq compile -w -deprecated-since-9.0,-deprecated-from-Coq $FJ "$1" ); }
R="$F/src/Bedrock/End2End/RupicolaCrypto"
for f in Spec Broadcast; do rc "$R/$f.v" > /dev/null; done
python3 "$root/tools/patch_chacha20_ctr.py" "$R/ChaCha20.v" proofs/ChaChaCtr.v
for s in spec/Hex.v spec/ChaCha20.v spec/TestChaCha20.v spec/Poly1305.v spec/TestPoly1305.v; do rc "$s" > /dev/null; done
CA='closed\|axiom'
rc proofs/ChaChaCtr.v | tee "$WORK/chacha-ctr-axioms.txt" | grep -i "$CA" || true
rc proofs/ChaChaBridge.v | grep -i "$CA" || true
rc proofs/ChaChaMain.v | grep -i "$CA" || true
rc proofs/Poly1305Bridge.v | grep -i "$CA" || true
# Poly1305 en bedrock2 : corps 2^130-5 generique (genere depuis Field25519 de fiat), puis code, preuves et taille RV32IM
python3 "$root/tools/gen_field1305.py" "$F/src/Bedrock/End2End/X25519/Field25519.v" proofs/Field1305Gen.v
for s in proofs/ArrByte.v proofs/PolyLoop.v proofs/Poly1305Lists.v proofs/Field1305Gen.v proofs/Poly1305Field.v; do rc "$s" > /dev/null; done
rc proofs/Poly1305Code.v | grep -i "$CA" || true
rc proofs/Poly1305Size.v | tail -12
# AEAD ChaCha20-Poly1305 (RFC 8439 2.8) : chiffrement par blocs, MAC, aead_seal (seal_ok) et aead_open (open_ok) prouves contre spec/Poly1305.v, taille et rejeu RV32IM
rc proofs/ChaChaLists.v > /dev/null
for s in proofs/AeadCode.v proofs/AeadLists.v proofs/AeadMac.v proofs/AeadLens.v proofs/AeadEnc.v proofs/AeadSeal.v proofs/AeadCmp.v proofs/AeadOpen.v; do
  rc "$s" | grep -i "$CA" || true
done
rc proofs/AeadSize.v | tail -12
# rejeu de aead_seal et aead_open sur l'image RV32IM (RFC 8439 2.8.2 + tirages aleatoires, references par python3 `cryptography`)
bash "$root/tools/aead/run-tests.sh" "$B"
