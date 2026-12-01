#!/bin/bash
# Jalon 5 : rejoue sur l'image RV32IM (compilateur prouve de bedrock2) la fonction ed25519_verify sur les vecteurs de
# tools/ed25519/vecteurs-j5.txt (attendu = Ed25519.verify de la specification Rocq ; regenerables par gen-vecteurs-j5.sh).
# Prerequis : sorties (Redirect) de proofs/Ed25519J5Size.v dans DOSSIER : ed25519-j5-code.out, ed25519-j5-finfo.out
# (et, pour la verification de la pile, ed25519-j5-stack.out).   Usage : tools/ed25519/run-tests-j5.sh [DOSSIER [VECTEURS]]
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
d="${1:-.}"
vec="${2:-$here/vecteurs-j5.txt}"
tmp="$(mktemp -d)"
tr -c '0-9\n' ' ' < "$d/ed25519-j5-code.out" | tr -s ' ' '\n' | grep -E '^[0-9]+$' > "$tmp/code.txt"
tr -d '\n' < "$d/ed25519-j5-finfo.out" | grep -o '"[a-z0-9_]*", *[0-9]*' | sed 's/"//g; s/,//' > "$tmp/finfo.txt"
# pile annoncee de ed25519_verify (mots), si la table est fournie
if [ -f "$d/ed25519-j5-stack.out" ]; then
  tr -d '\n' < "$d/ed25519-j5-stack.out" | grep -o '"ed25519_verify", *[0-9]*' | sed 's/.*, *//' > "$tmp/stack.txt"
else : > "$tmp/stack.txt"; fi
cc -O2 -o "$tmp/verify" "$here/verify.c"
"$tmp/verify" "$tmp/code.txt" "$tmp/finfo.txt" "$vec" "$tmp/stack.txt"
