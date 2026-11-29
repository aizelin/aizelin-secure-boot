(** Poly1305 (RFC 8439 §2.5) et AEAD ChaCha20-Poly1305 (§2.8). Octets : [Z] dans [0, 256). *)
From Stdlib Require Import ZArith List.
From AizelinSB Require Import ChaCha20.
Import ListNotations.
Open Scope Z_scope.

Definition p1305 : Z := 2^130 - 5.
Definition clamp_mask : Z := 0x0ffffffc0ffffffc0ffffffc0fffffff.

(** Un bloc de [n] octets (1 <= n <= 16) est lu petit-boutiste, puis on lui ajoute le bit [2^(8n)]. *)
Definition block_value (b : list Z) : Z := le_to_Z b + 2 ^ (8 * Z.of_nat (length b)).

Definition poly1305_acc (r : Z) (m : list Z) : Z :=
  fold_left (fun acc b => ((acc + block_value b) * r) mod p1305) (chunk 16 m) 0.

(** [key] : 32 octets ; [r] est la moitié basse, masquée ; [s] la moitié haute. *)
Definition poly1305_r (key : list Z) : Z := Z.land (le_to_Z (firstn 16 key)) clamp_mask.
Definition poly1305_s (key : list Z) : Z := le_to_Z (skipn 16 key).

Definition poly1305 (key m : list Z) : list Z :=
  Z_to_le (poly1305_acc (poly1305_r key) m + poly1305_s key) 16. (* les 16 octets de poids faible, c.-a-d. modulo 2^128 *)

(** AEAD (§2.8) : nonce de 12 octets. *)
Definition pad16 (l : list Z) : list Z := repeat 0 ((16 - length l mod 16) mod 16).

Definition mac_data (aad ct : list Z) : list Z :=
  aad ++ pad16 aad ++ ct ++ pad16 ct ++ Z_to_le (Z.of_nat (length aad)) 8 ++ Z_to_le (Z.of_nat (length ct)) 8.

Definition otk (key nonce : list Z) : list Z := firstn 32 (chacha20_block key 0 nonce).

Definition aead_seal (key nonce aad pt : list Z) : list Z * list Z :=
  let ct := chacha20_encrypt key 1 nonce pt in
  (ct, poly1305 (otk key nonce) (mac_data aad ct)).

Definition aead_open (key nonce aad ct tag : list Z) : option (list Z) :=
  if list_eq_dec Z.eq_dec (poly1305 (otk key nonce) (mac_data aad ct)) tag
  then Some (chacha20_encrypt key 1 nonce ct) else None.
