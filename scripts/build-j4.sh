#!/bin/bash
# Jalon 4 : arbre bedrock2 unique (celui de fiat-crypto, $F) pour SHA-512 (jalon 2), le corps (jalon 3) et Ed25519 (jalon 4).
# Compile spec/, src/verify/ et proofs/ dans l'ordre des dependances, puis verifie : aucun Admitted, Print Assumptions.
# Variables : F fiat-crypto deja construit (defaut ~/sb4/fiat, voir scripts/build-field.sh), WORK dossier de travail (defaut ~/sb4/j4),
#             ONLY="Fichier ..." pour ne compiler qu'une partie. Sous WSL, switch opam riscv-verified.
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
F=${F:-$HOME/sb4/fiat}; WORK=${WORK:-$HOME/sb4/j4}
export PATH="$HOME/.opam/riscv-verified/bin:$PATH" TERM=dumb
[ -n "${KEEP:-}" ] || rm -rf "$WORK"; mkdir -p "$WORK"; cp -r "$root/spec" "$root/proofs" "$root/src" "$root/tools" "$WORK/"; cd "$WORK"
mkdir -p sha; mv proofs/Sha512*.v sha/
FF="-Q $F/src Crypto -Q $F/rewriter/src/Rewriter Rewriter -I $F/rewriter/src/Rewriter/Util/plugins -Q $F/coqprime/src/Coqprime Coqprime -Q $F/rupicola/src/Rupicola Rupicola -Q $F/rupicola/bedrock2/bedrock2/src/bedrock2 bedrock2 -Q $F/rupicola/bedrock2/bedrock2/src/bedrock2Examples bedrock2Examples -Q $F/rupicola/bedrock2/compiler/src/compiler compiler -Q $F/rupicola/bedrock2/deps/riscv-coq/src/riscv riscv -Q $F/rupicola/bedrock2/deps/coqutil/src/coqutil coqutil -Q spec AizelinSB -Q src/verify AizelinSB -Q sha AizelinSB -Q proofs AizelinSBProofs"
rc() { echo "== $1"; local TMO=3000; case "$1" in *Ed25519Recover*) TMO=14400;; *Ed25519Vectors4*) TMO=5400;; esac; ( ulimit -v 9000000; /usr/bin/time -f "%e s %M Ko" timeout ${TMO:-3000} rocq compile -w -deprecated-since-9.0,-deprecated-from-Coq,-notation-overridden $FF "$1" ) 2>&1 | grep -v "^Warning\|deprecated\|tolerat\|higher level\|level at\|custom:\|Abbreviation\|output-directory" ; [ -f "${1%.v}.vo" ] || { echo "ECHEC $1"; exit 1; }; }
ALL="spec/Hex spec/Sha512 spec/Ed25519
 sha/Sha512Bits sha/Sha512Spec sha/Sha512Pad src/verify/Sha512Code sha/Sha512Mem sha/Sha512Prims sha/Sha512Block sha/Sha512Steps sha/Sha512Sched sha/Sha512Round sha/Sha512Fold sha/Sha512Loop sha/Sha512Compress sha/Sha512Tail sha/Sha512Main sha/Sha512Size sha/Sha512C sha/Sha512Assumptions
 proofs/Field25519Bridge proofs/Field25519Codec proofs/Field25519Axioms proofs/Field25519Size
 proofs/Bits src/verify/Ed25519Code src/verify/Sc25519Code proofs/Bytes proofs/Sc25519 proofs/Ed25519Calls proofs/Ed25519DecodeZ proofs/Ed25519Fe proofs/Ed25519Pow proofs/Ed25519Point proofs/Ed25519PointZ proofs/Ed25519Smul proofs/Ed25519SmulLoop proofs/Ed25519DecodeY proofs/Ed25519Recover proofs/Ed25519Decode
 proofs/Ed25519J4Size proofs/Ed25519Vectors4"
for m in ${ONLY:-$ALL}; do rc "$m.v"; done
echo "== Admitted :"; grep -n "Admitted\|admit\." proofs/*.v sha/*.v src/verify/*.v || echo aucun
echo PASS
