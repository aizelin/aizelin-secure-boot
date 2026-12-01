#!/bin/bash
# Jalon 6a : assemble l'image de demarrage securise (RAM de 64 Kio, plan de proofs/BootPlan.v), la signe avec une CLE DE TEST
# (graine publique, fixee ci-dessous : aucune cle reelle n'est utilisee ni produite par ce depot) et la simule :
# image valide -> `mret` avec a0 = 1 ; image alteree dans un octet signe, la signature ou la cle -> boucle d'arret ;
# octet non signe altere -> `mret` (ces octets sont arbitraires pour les preuves du noyau, decision D3).
# Prerequis : gcc, openssl >= 3 ; sorties (Redirect) de proofs/BootPlan.v, Boot0.v et Ed25519J5Size.v dans DOSSIER
# (boot-segs.out, boot0-words.out, boot0-addrs.out, ed25519-j5-code.out, ed25519-j5-finfo.out) ; KImageWords.v du depot du noyau.
# Usage : scripts/boot-image.sh [DOSSIER [KImageWords.v]]      Sortie : build/boot/{kernel.bin,msg.bin,sig.bin,pub.bin,image.bin}
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(dirname "$here")"
d="${1:-$root/build/rocq-out}"
kv="${2:-$root/../RISC-V/proofs/kernel/KImageWords.v}"
b="$root/build/boot"; mkdir -p "$b"
CC="${CC:-gcc}"
"$CC" -O2 -D__USE_MINGW_ANSI_STDIO=1 -o "$b/mkimage" "$root/tools/boot/mkimage.c"
"$CC" -O2 -D__USE_MINGW_ANSI_STDIO=1 -o "$b/boot-sim" "$root/tools/boot/boot-sim.c" 2>/dev/null
# (boot0_base, VERIFY, KC, CRED, TAB, CST, PBUF, PS, PW)
read -r B0 VERIFY KC CRED TAB CST PBUF PS PW < <(tr -c '0-9\n' ' ' < "$d/boot0-addrs.out" | tr -s ' ' '\n' | grep -E '^[0-9]+$' | paste -sd' ')

"$b/mkimage" kernel "$kv" "$b/kernel.bin"
"$b/mkimage" msg "$b/kernel.bin" "$d/boot-segs.out" "$b/msg.bin"

# cle de TEST : graine = 32 octets ASCII publics, enveloppe PKCS#8 (RFC 8410)
seed_hex="$(printf 'aizelin-secureboot-TESTKEY-0001!' | od -An -tx1 | tr -d ' \n')"
der_hex="302e020100300506032b657004220420$seed_hex"
printf "$(echo "$der_hex" | sed 's/../\\x&/g')" > "$b/testkey.der"
openssl pkey -inform DER -in "$b/testkey.der" -out "$b/testkey.pem"
openssl pkey -in "$b/testkey.pem" -pubout -outform DER | tail -c 32 > "$b/pub.bin"
openssl pkeyutl -sign -inkey "$b/testkey.pem" -rawin -in "$b/msg.bin" -out "$b/sig.bin"   # R || S (64 octets)

"$b/mkimage" img "$b/kernel.bin" "$d/boot-segs.out" "$d/ed25519-j5-code.out" "$d/ed25519-j5-finfo.out" \
  "$d/boot0-words.out" "$d/boot0-addrs.out" "$root/tools/ed25519/vecteurs-j5.txt" "$b/sig.bin" "$b/pub.bin" "$b/image.bin"
sha256sum "$b/image.bin" | cut -c1-16 | sed 's/^/image.bin sha256 (16 car.) : /'

fail=0
run() { # nom attendu(0=MRET,1=SPIN) flips...
  local name="$1" want="$2"; shift 2
  local out rc
  set +e; "$b/boot-sim" "$b/image.bin" "$B0" "$@" > "$b/sim.out" 2>&1; rc=$?; set -e
  out="$(tail -n 2 "$b/sim.out" | tr '\n' ' ')"
  local verdict=OK; [ "$rc" = "$want" ] || { verdict="ECHEC (attendu $want)"; fail=1; }
  printf '%-34s %s [sortie %s] %s\n' "$name" "$out" "$rc" "$verdict"
}
run "image valide" 0
run "octet signe 0x0061 (debut du noyau)" 1 0x61
run "octet signe 0x0100 (noyau)" 1 0x100
run "octet signe 0x0300 (noyau)" 1 0x300
run "octet signe 0x3000 (programme)" 1 0x3000
run "octet de la signature (R)" 1 $((CRED + 3))
run "octet de la cle publique (A)" 1 $((CRED + 40))
run "octet de la signature (S)" 1 $((CRED + 70))
run "octet de la table des segments" 1 $((TAB + 9))
run "octet de K" 1 $((KC + 17))
run "non signe 0x00E0 (trou)" 0 0xE0
run "non signe 0x0278 (trou)" 0 0x278
run "non signe 0x0750 (trou)" 0 0x750
run "non signe 0x1000 (pile du noyau)" 0 0x1000
run "non signe 0x3F00 (trou)" 0 0x3F00
[ "$fail" = 0 ] && echo "boot-image : tous les cas attendus" || { echo "boot-image : ECHEC"; exit 1; }
