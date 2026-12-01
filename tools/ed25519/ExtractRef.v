(** Jalon 5 : la spécification exécutable [spec/Ed25519.v] (RFC 8032) extraite en OCaml (entiers de Zarith), pour engendrer les
    vecteurs de [tools/ed25519/vecteurs-j5.txt] sans passer par [vm_compute] (une vérification y coûte environ 50 s ; extraite,
    quelques millisecondes). Le code extrait est exactement celui de la spécification : [verify], [sign], etc. ne sont pas réécrits.
    Usage : voir [tools/ed25519/gen-vecteurs-j5.sh]. *)
From Stdlib Require Import ZArith List.
From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlZBigInt.
From AizelinSB Require Import Sha512 Ed25519.

Extraction Language OCaml.
Extraction "ed25519_ref.ml" Ed25519.verify Ed25519.verify_strict Ed25519.sign Ed25519.public_key Ed25519.decode_point
  Ed25519.encode_point Ed25519.padd Ed25519.pmul Ed25519.B Ed25519.d Ed25519.sqrt_m1 Ed25519.L Ed25519.p Sha512.K Sha512.sha512.
