#!/bin/bash
# Vecteurs longs (hors build par defaut) : un million de « a ». Prerequis : scripts/build.sh deja passe (dossier build/).
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH"
cd "$root/build" && cp -r ../spec/long spec/ || exit 1
python3 "$root/scripts/rocq-guard.py" ${1:-4000000} rocq compile -w -deprecated-since-9.0 -Q spec AizelinSB spec/long/TestSha512Long.v && echo PASS || { echo FAIL; exit 1; }
