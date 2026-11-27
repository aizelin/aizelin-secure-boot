#!/bin/bash
# Vecteurs longs (hors build par defaut) : un million de « a », TEST 1024 de la RFC 8032. Prerequis : scripts/build.sh deja passe (dossier build/).
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH"
cd "$root/build" && cp -r ../spec/long spec/ || exit 1
rc=0
for f in ${LONG_FILES:-spec/long/*.v}; do
  python3 "$root/scripts/rocq-guard.py" ${1:-4000000} rocq compile -w -deprecated-since-9.0 -Q spec AizelinSB "$f" && echo "ok $f" || { echo "ECHEC $f"; rc=1; }
done
[ $rc -eq 0 ] && echo PASS || echo FAIL
exit $rc
