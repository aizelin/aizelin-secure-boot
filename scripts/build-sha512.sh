#!/bin/bash
# Compile le code bedrock2 de SHA-512 et ses preuves (WSL, switch opam riscv-verified, sous scripts/rocq-guard.py).
# Usage : scripts/build-sha512.sh [PLAFOND_KO]
# Variable B : racine d'un bedrock2 déjà construit (sous-module deps/bedrock2 d'Aizelin, patché ; make processor fait).
#   Par défaut $HOME/sb-deps/bedrock2 (copie de deps/ du dépôt Aizelin au tag de AIZELIN_TAG).
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
B=${B:-$HOME/sb-deps/bedrock2}
ROCQ_BIN=${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}
export PATH="$ROCQ_BIN:$PATH"
W=${W:-$HOME/sb-build}
rm -rf "$W" && mkdir -p "$W"
cp "$root"/spec/Sha512.v "$root"/proofs/*.v "$root"/src/verify/*.v "$W"/
cd "$W"
flags="-Q $B/deps/coqutil/src/coqutil coqutil -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/bedrock2/src/bedrock2Examples bedrock2Examples -Q $B/compiler/src/compiler compiler -Q $B/LiveVerif/src/LiveVerif LiveVerif -Q $B/processor/src/processor processor -Q $B/deps/kami/Kami Kami -Q . AizelinSB"
mods="Sha512 Sha512Bits Sha512Spec Sha512Pad Sha512Code Sha512Mem Sha512Prims Sha512Block Sha512Steps Sha512Sched Sha512Round Sha512Fold Sha512Loop Sha512Compress Sha512Tail Sha512Main Sha512Size Sha512C Sha512Assumptions"
for f in $mods; do
  echo "== $f"
  python3 "$root/scripts/rocq-guard.py" ${1:-4000000} rocq compile -w -deprecated-since-9.0 $flags $f.v 2>&1 | grep -v "^Warning\|deprecated\|tolerat\|higher level\|level at\|custom:\|Abbreviation\|default-output-directory\|output-directory" || true
  [ -f $f.vo ] || { echo "ECHEC $f"; exit 1; }
done
if grep -n "Admitted\|admit" "$root"/proofs/Sha512{Bits,Spec,Pad,Mem,Prims,Block,Steps,Sched,Round,Fold,Loop,Compress,Tail,Main}.v; then echo "ADMIS PRESENTS"; exit 1; fi
echo PASS
