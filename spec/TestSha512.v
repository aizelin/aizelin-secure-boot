(** Vecteurs SHA-512 : FIPS 180-4 (exemples SHA-512 du NIST : "abc", message de 896 bits, message vide). *)
From Stdlib Require Import ZArith String List.
From AizelinSB Require Import Hex Sha512.
Open Scope string_scope.

Example sha512_abc :
  bytes_to_hex (sha512 (ascii_bytes "abc")) =
  "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f".
Proof. vm_compute. reflexivity. Qed.

Example sha512_empty :
  bytes_to_hex (sha512 nil) =
  "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e".
Proof. vm_compute. reflexivity. Qed.

Example sha512_896bits :
  bytes_to_hex (sha512 (ascii_bytes "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")) =
  "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909".
Proof. vm_compute. reflexivity. Qed.

(** Constantes initiales : premier et dernier mots (FIPS 180-4 §5.3.5, §4.2.3). *)
Example h0_first : nth 0 H0 0%Z = 0x6a09e667f3bcc908%Z.   Proof. vm_compute. reflexivity. Qed.
Example h0_last : nth 7 H0 0%Z = 0x5be0cd19137e2179%Z.    Proof. vm_compute. reflexivity. Qed.
Example k_first : nth 0 K 0%Z = 0x428a2f98d728ae22%Z.     Proof. vm_compute. reflexivity. Qed.
Example k_last : nth 79 K 0%Z = 0x6c44198c4a475817%Z.     Proof. vm_compute. reflexivity. Qed.
