#!/bin/bash
# Jalon 5 : rejoue sur l'image RV32IM (compilateur prouve de bedrock2) aead_seal puis aead_open : vecteur du RFC 8439 2.8.2 et tirages aleatoires
# (ouverture : tags, chiffres, AAD et cles alteres rejetes, sortie inchangee).
# Prerequis : sorties (Redirect) de proofs/AeadSize.v dans DOSSIER : aead-code.out, aead-finfo.out ; python3 + `cryptography`.
# Usage : tools/aead/run-tests.sh [DOSSIER]
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
d="${1:-.}"
tmp="$(mktemp -d)"
tr -c '0-9\n' ' ' < "$d/aead-code.out" | tr -s ' ' '\n' | grep -E '^[0-9]+$' > "$tmp/code.txt"
tr -d '\n' < "$d/aead-finfo.out" | grep -o '"[a-z0-9_]*", *[0-9]*' | sed 's/"//g; s/,//' > "$tmp/finfo.txt"
python3 "$here/vectors.py" > "$tmp/vec.txt"
python3 "$here/vectors-open.py" > "$tmp/vec-open.txt"
cc -O2 -o "$tmp/rv32im-aead" "$here/rv32im.c"
"$tmp/rv32im-aead" "$tmp/code.txt" "$tmp/finfo.txt" "$tmp/vec.txt"
"$tmp/rv32im-aead" "$tmp/code.txt" "$tmp/finfo.txt" "$tmp/vec-open.txt" open
rm -rf "$tmp"
