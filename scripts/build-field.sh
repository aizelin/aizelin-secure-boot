#!/bin/bash
# Jalon 3 : arithmetique du corps GF(2^255-19) (fiat-crypto, bedrock2, 32 bits) reliee a spec/.
# Compile fiat-crypto (copie de travail, bedrock2 propre a cette copie), puis proofs/Field25519*.v, puis rejoue les vecteurs
# sur l'image RV32IM.  A lancer sous WSL (switch opam riscv-verified) ; compter ~35 min pour fiat-crypto (-j2/-j3), 10 min ensuite.
#
# Variables : FIAT_SRC  fiat-crypto au commit de env/versions.env, sous-modules inclus (defaut ~/ext/dl/fiat-crypto)
#             WORK      dossier de travail (defaut ~/sb3)
#             FIAT_BUILT=1  saute la compilation de fiat-crypto (deja faite dans $WORK/fiat)
# Ne JAMAIS pointer rupicola/bedrock2 vers un autre arbre compile (lien symbolique) : le make de fiat y reconstruit des fichiers
# en place (incident du 2026-11-27).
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
    timeout 12000 make -j2 bedrock2 bedrock2-compiler rupicola
    timeout 12000 make -j3 src/Bedrock/End2End/X25519/Field25519.vo src/Bedrock/Group/AdditionChains.vo ) 2>&1 | tee "$WORK/fiat-build.log" | tail -3
fi

FF="-Q $F/src Crypto -Q $F/rewriter/src/Rewriter Rewriter -I $F/rewriter/src/Rewriter/Util/plugins -Q $F/coqprime/src/Coqprime Coqprime -Q $F/rupicola/src/Rupicola Rupicola -Q $F/rupicola/bedrock2/bedrock2/src/bedrock2 bedrock2 -Q $F/rupicola/bedrock2/bedrock2/src/bedrock2Examples bedrock2Examples -Q $F/rupicola/bedrock2/compiler/src/compiler compiler -Q $F/rupicola/bedrock2/deps/riscv-coq/src/riscv riscv -Q $F/rupicola/bedrock2/deps/coqutil/src/coqutil coqutil"
B="$WORK/j3"; rm -rf "$B"; mkdir -p "$B"
cp -r "$root/spec" "$root/proofs" "$root/tools" "$B/"
cd "$B"
FJ="$FF -Q spec AizelinSB -Q proofs AizelinSBProofs"
rc() { echo "== $1"; ( ulimit -v 9000000; timeout 3000 rocq compile -w -deprecated-since-9.0,-deprecated-from-Coq $FJ "$1" ); }
for s in spec/Hex.v spec/Sha512.v spec/Ed25519.v; do rc "$s" > /dev/null; done
rc proofs/Field25519Bridge.v
rc proofs/Field25519Codec.v
rc proofs/Field25519Axioms.v | tee "$WORK/field-axioms.txt"
grep -c "Closed under the global context" "$WORK/field-axioms.txt"
rc proofs/Field25519Size.v | tail -12
rc proofs/Field25519Vectors.v | tail -3
bash tools/field/run-tests.sh .
