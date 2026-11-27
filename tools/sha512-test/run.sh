#!/bin/bash
# Usage : bash tools/sha512-test/run.sh  (WSL ; riscv64-unknown-elf-gcc, qemu-system-riscv32, python3 présents)
# Prérequis : src/verify/sha512.gen.c et src/verify/ktab.h (engendrés par proofs/Sha512C.v, voir scripts/build-sha512.sh).
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
d=$(mktemp -d)
cp "$root"/tools/sha512-test/{crt0.S,link.ld,harness.c} "$root"/src/verify/sha512.gen.c "$root"/src/verify/ktab.h "$d"/
cd "$d"
mkdir -p stub; echo "void *memcpy(void *, const void *, unsigned long);" > stub/string.h; echo "#define static_assert _Static_assert" > stub/assert.h
riscv64-unknown-elf-gcc -march=rv32im_zicsr -mabi=ilp32 -O1 -ffreestanding -nostdlib -static -Istub -Wl,-T,link.ld crt0.S harness.c -o test.elf 2>&1 | grep -v "warning: " || true
timeout 600 qemu-system-riscv32 -machine virt -nographic -bios none -kernel test.elf -serial stdio -monitor none > got.txt
python3 "$root"/tools/sha512-test/ref.py > want.txt
if cmp -s got.txt want.txt; then echo "SHA512 CROISE : $(wc -l < got.txt) vecteurs identiques (bedrock2 RV32IM sous QEMU = hashlib)"; else echo "ECART"; diff got.txt want.txt | head; exit 1; fi
rm -rf "$d"
