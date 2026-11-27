#!/bin/bash
# Compile la specification (WSL, switch opam riscv-verified), sous garde memoire. Usage : scripts/build.sh [PLAFOND_KO]
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ROCQ_BIN=${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}
export PATH="$ROCQ_BIN:$PATH"
cd "$root"
rm -rf build && mkdir build
cp -r spec build/ && cp _CoqProject build/
cd build
rc=0
for f in $(grep '\.v$' _CoqProject); do
  python3 "$root/scripts/rocq-guard.py" ${1:-4000000} rocq compile -w -deprecated-since-9.0 -Q spec AizelinSB "$f" || { echo "ECHEC $f"; rc=1; break; }
  echo "ok $f"
done
[ $rc -eq 0 ] && echo PASS || echo FAIL
exit $rc
