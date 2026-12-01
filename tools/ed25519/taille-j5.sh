#!/bin/bash
# Jalon 5 : tableau par fonction (instructions, octets, pile en mots) a partir des sorties de proofs/Ed25519J5Size.v
# (ed25519-j5-sizes.out, ed25519-j5-stack.out dans DOSSIER). Usage : tools/ed25519/taille-j5.sh [DOSSIER] > tableau.md
set -euo pipefail
d="${1:-.}"
tmp="$(mktemp -d)"
tr -d '\n' < "$d/ed25519-j5-sizes.out" | grep -o '"[a-z0-9_]*", *[0-9]*' | sed 's/"//g; s/, */ /' > "$tmp/sizes.txt"
tr -d '\n' < "$d/ed25519-j5-stack.out" | grep -o '"[a-z0-9_]*", *[0-9]*' | sed 's/"//g; s/, */ /' > "$tmp/stack.txt"
cat > "$tmp/groups.txt" <<'G'
SHA-512 add64 bsig0 bsig1 ssig0 ssig1 be32 put_be32 blk_step sched_step round_step copy_step fold_step compress pad_step copy_out sha512
corps/field fe25519_mul fe25519_square fe25519_add fe25519_sub fe25519_carry_add fe25519_carry_sub fe25519_from_bytes fe25519_to_bytes fe25519_copy fe25519_from_word fe25519_inv
derivees/derived ge_add ge_dbl ge_cache ge_copy ge_zero fe_x2pre fe_sq fe_mul2 fe_neg fe_copy1 fe_const0 fe_const1 fe25519_pow22523
jalon4 ge_smul_step ge_smul ge_decode_y ge_recover_x ge_decode sc_sub_limb sc_step sc_reduce bytes_eq
jalon5 sc_check ge_dbl3 ge_peq vf_decode vf_hash vf_right vf_left ed25519_verify
G
echo "| fonction / function | groupe / group | instructions | octets / bytes | pile / stack (mots / words) |"
echo "|---|---|---:|---:|---:|"
awk 'FILENAME==ARGV[1]{ sz[$1]=$2; next } FILENAME==ARGV[2]{ st[$1]=$2; next }
     { g=$1; for (i=2;i<=NF;i++) { n=$i; printf "| `%s` | %s | %d | %d | %d |\n", n, g, sz[n], sz[n]*4, st[n]; ti+=sz[n] } }
     END { printf "| **total** | | **%d** | **%d** | |\n", ti, ti*4 }' "$tmp/sizes.txt" "$tmp/stack.txt" "$tmp/groups.txt"
