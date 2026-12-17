#!/bin/bash
# Jalon 6a : recoupe src/boot0.s (assembleur GNU, lisible) avec proofs/Boot0.v (liste riscv-coq prouvee) : les 65 mots
# assembles doivent etre ceux de Encode.encode (sortie Redirect "boot0-words" de Boot0.v).
# Prerequis : riscv64-unknown-elf-{as,ld,objcopy} (sur la machine de build : paquet binutils-riscv64-unknown-elf) ; sorties de Boot0.v
# (boot0-words.out, boot0-addrs.out) dans DOSSIER.   Usage : scripts/boot0-check.sh [DOSSIER]
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(dirname "$here")"
d="${1:-$root/build/rocq-out}"
P="${RV_PREFIX:-riscv64-unknown-elf-}"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
# (boot0_base, VERIFY, KC, CRED, TAB, CST, PBUF, PS, PW)
read -r B0 VERIFY KC CRED TAB CST PBUF PS PW < <(tr -c '0-9\n' ' ' < "$d/boot0-addrs.out" | tr -s ' ' '\n' | grep -E '^[0-9]+$' | paste -sd' ')
"${P}as" -march=rv32im -mabi=ilp32 -o "$tmp/b0.o" "$root/src/boot0.s"
"${P}ld" -m elf32lriscv -Ttext="$(printf 0x%x "$B0")" -e boot0 \
  --defsym PW="$PW" --defsym PS="$PS" --defsym PBUF="$PBUF" --defsym SP0=0x8000 \
  --defsym CST="$CST" --defsym KC="$KC" --defsym CRED="$CRED" --defsym TAB="$TAB" --defsym VERIFY="$VERIFY" \
  -o "$tmp/b0.elf" "$tmp/b0.o"
"${P}objcopy" -O binary -j .text "$tmp/b0.elf" "$tmp/b0.bin"
# mots (decimaux, petit-boutistes) de l'assembleur
od -An -v -tu4 -w4 "$tmp/b0.bin" | tr -d ' ' > "$tmp/asm.txt"
tr -c '0-9\n' ' ' < "$d/boot0-words.out" | tr -s ' ' '\n' | grep -E '^[0-9]+$' > "$tmp/rocq.txt"
n1=$(wc -l < "$tmp/asm.txt"); n2=$(wc -l < "$tmp/rocq.txt")
if cmp -s "$tmp/asm.txt" "$tmp/rocq.txt"; then
  echo "boot0 : $n1 mots, assembleur GNU = Encode.encode (Boot0.v)"
else
  echo "ECHEC : assembleur ($n1 mots) != Boot0.v ($n2 mots)"; diff "$tmp/asm.txt" "$tmp/rocq.txt" | head -20; exit 1
fi
