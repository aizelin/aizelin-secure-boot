#!/bin/bash
# Mesure : essai fonctionnel sur l'hote, puis taille RV32IM (riscv64-unknown-elf-gcc). Usage : bash tools/size/run.sh
set -e
cd "$(dirname "$0")"
gcc -O1 -o /tmp/edsize_test test.c ed25519_verify.c && /tmp/edsize_test
for o in -Os -O2; do
  riscv64-unknown-elf-gcc $o -march=rv32im_zicsr -mabi=ilp32 -ffreestanding -nostdlib -c ed25519_verify.c -o /tmp/edsize.o 2>&1 || \
  riscv64-unknown-elf-gcc $o -march=rv32im -mabi=ilp32 -ffreestanding -nostdlib -c ed25519_verify.c -o /tmp/edsize.o
  echo "== $o"; riscv64-unknown-elf-size /tmp/edsize.o
done
