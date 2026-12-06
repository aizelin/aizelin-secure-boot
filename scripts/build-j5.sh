#!/bin/bash
# Jalon 5 : compile les fichiers du jalon 5 contre l'arbre du jalon 4 (meme WORK que scripts/build-j4.sh, defaut ~/sb4/j4).
# Si WORK ne contient pas encore le jalon 4 compile (Ed25519Decode.vo), lance d'abord scripts/build-j4.sh (long : plusieurs heures).
# Variables : WORK, F (voir build-j4.sh) ; ONLY="src/verify/X proofs/Y" pour ne compiler qu'une partie.
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WORK=${WORK:-$HOME/sb4/j4}; export WORK
J5="src/verify/Verify5Code proofs/Ed25519ScCheck proofs/Ed25519Dbl3 proofs/Ed25519Peq proofs/Ed25519VerifyMem proofs/Ed25519VerifyPure proofs/Ed25519VfLeft proofs/Ed25519VfRight proofs/Ed25519VfHash proofs/Ed25519VfDecode proofs/Ed25519Verify proofs/LeakToPlain proofs/Ed25519Sha512Bridge proofs/Ed25519VerifyFinal proofs/Ed25519Table proofs/Ed25519Closed proofs/Ed25519J5Size proofs/BootPlan proofs/Boot0 proofs/Boot0Safe proofs/Boot0Isa proofs/Boot0Steps proofs/Boot0Mono proofs/Boot0MonoX proofs/Boot0Tail proofs/Boot0Metric proofs/Boot0VerifyComp proofs/Boot0PR proofs/Boot0Verify proofs/Boot0Call proofs/Boot0Fetch proofs/Boot0Jump proofs/Boot0Loop proofs/Boot0Copy proofs/Boot0Inst proofs/Boot0Inst2 proofs/Boot0Inst3 proofs/Boot0Inst4 proofs/Boot0Bytes proofs/Boot0Final proofs/Boot0Final2 proofs/Boot0Regs proofs/Boot0Blob proofs/Boot0MokChain proofs/Boot0MokSep proofs/Boot0Mok proofs/Boot0SCallOk proofs/Boot0Compose"
if [ ! -f "$WORK/proofs/Ed25519Decode.vo" ]; then bash "$root/scripts/build-j4.sh" || exit 1; fi
for f in ${ONLY:-$J5}; do rm -f "$WORK/$f.vo"; done
ONLY="${ONLY:-$J5}" KEEP=1 exec bash "$root/scripts/build-j4.sh"
