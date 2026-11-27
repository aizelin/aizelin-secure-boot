(** Vecteur long de FIPS 180-4 : un million de « a ». Hors build par défaut : scripts/build-long.sh. *)
From Stdlib Require Import ZArith String List.
From AizelinSB Require Import Hex Sha512.
Open Scope string_scope.

Example sha512_million_a :
  bytes_to_hex (sha512 (repeat_z 97 1000000)) =
  "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973ebde0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b".
Proof. vm_compute. reflexivity. Qed.
