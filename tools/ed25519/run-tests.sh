#!/bin/bash
# Jalon 4 : rejoue sur l'image RV32IM (compilateur prouve de bedrock2) les vecteurs calcules par la specification.
# Prerequis : sorties (Redirect) de proofs/Ed25519J4Size.v et proofs/Ed25519Vectors4.v dans DOSSIER :
#   ed25519-j4-code.out, ed25519-j4-finfo.out, ed25519-j4-vecteurs.out.   Usage : tools/ed25519/run-tests.sh [DOSSIER]
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
d="${1:-.}"
tmp="$(mktemp -d)"
tr -c '0-9\n' ' ' < "$d/ed25519-j4-code.out" | tr -s ' ' '\n' | grep -E '^[0-9]+$' > "$tmp/code.txt"
tr -d '\n' < "$d/ed25519-j4-finfo.out" | grep -o '"[a-z0-9_]*", *[0-9]*' | sed 's/"//g; s/,//' > "$tmp/finfo.txt"
tr -d '\n' < "$d/ed25519-j4-vecteurs.out" | grep -o '"[CDMR] [0-9a-f ]*"' | tr -d '"' > "$tmp/vec.txt"
cc -O2 -o "$tmp/ge" "$here/ge.c"
"$tmp/ge" "$tmp/code.txt" "$tmp/finfo.txt" "$tmp/vec.txt"
