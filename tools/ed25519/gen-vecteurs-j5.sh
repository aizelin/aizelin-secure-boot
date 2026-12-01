#!/bin/bash
# Jalon 5 : engendre tools/ed25519/vecteurs-j5.txt. Les resultats attendus sont ceux de Ed25519.verify (spec/Ed25519.v), extraite
# en OCaml (ExtractRef.v) puis executee par ref.ml ; les signatures valides viennent de Ed25519.sign de la meme specification.
# Prerequis : rocq (Rocq 9.2), ocamlfind avec zarith, ocamlopt.   Usage : tools/ed25519/gen-vecteurs-j5.sh [SORTIE]
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
out="${1:-$here/vecteurs-j5.txt}"
tmp="$(mktemp -d)"
cp "$root/spec/Hex.v" "$root/spec/Sha512.v" "$root/spec/Ed25519.v" "$tmp/"
cp "$here/ExtractRef.v" "$here/ref.ml" "$tmp/"
cd "$tmp"
for f in Hex Sha512 Ed25519; do rocq compile -Q "$tmp" AizelinSB "$f.v"; done
rocq compile -Q "$tmp" AizelinSB ExtractRef.v
ocamlfind ocamlopt -package zarith -linkpkg ed25519_ref.mli ed25519_ref.ml ref.ml -o ref 2> "$tmp/ocamlopt.err" || { cat "$tmp/ocamlopt.err" >&2; exit 1; }
./ref "$root/spec/vectors/msg1024.hex" > "$out"
echo "ecrit : $out ($(grep -c '^V ' "$out") vecteurs)"
