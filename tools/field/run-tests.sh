#!/bin/bash
# Jalon 3 : rejoue sur l'image RV32IM (compilateur prouve de bedrock2) les vecteurs du corps calcules par la specification.
# Prerequis : sorties (Redirect) de proofs/Field25519Size.v et proofs/Field25519Vectors.v dans DOSSIER :
#   field25519-code.out, field25519-finfo.out, field25519-vecteurs.out.   Usage : tools/field/run-tests.sh [DOSSIER]
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
d="${1:-.}"
tmp="$(mktemp -d)"
tr -c '0-9\n' ' ' < "$d/field25519-code.out" | tr -s ' ' '\n' | grep -E '^[0-9]+$' > "$tmp/code.txt"
tr -d '\n' < "$d/field25519-finfo.out" | grep -o '"fe25519_[a-z_]*", *[0-9]*' | sed 's/"//g; s/,//' > "$tmp/finfo.txt"
tr -d '\n' < "$d/field25519-vecteurs.out" | grep -o '"[0-9a-f ]*"' | tr -d '"' > "$tmp/vec.txt"
cc -O2 -o "$tmp/rv32im" "$here/rv32im.c"
"$tmp/rv32im" "$tmp/code.txt" "$tmp/finfo.txt" "$tmp/vec.txt"
