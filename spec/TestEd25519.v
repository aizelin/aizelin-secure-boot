(** Vecteurs Ed25519 : RFC 8032 §7.1 (TEST 1, 2, 3, SHA(abc)), plus refus de signatures altérées. *)
From Stdlib Require Import ZArith String List.
From AizelinSB Require Import Hex Sha512 Ed25519.
Open Scope string_scope.

Record vec := mk { sk : string; pk : string; msg : string; sg : string }.

Definition t1 := mk "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
  "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a" ""
  "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b".
Definition t2 := mk "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb"
  "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c" "72"
  "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00".
Definition t3 := mk "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7"
  "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025" "af82"
  "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a".
Definition t_sha := mk "833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42"
  "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf"
  "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
  "dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b58909351fc9ac90b3ecfdfbc7c66431e0303dca179c138ac17ad9bef1177331a704".

(** Point de base : coordonnées de la RFC 8032 §5.1. *)
Example base_x : Bx = 15112221349535400772501151409588531511454012693041857206046113283949847762202%Z.
Proof. vm_compute. reflexivity. Qed.
Example base_y : By = 46316835694926478169428394003475163141307993866256225615783033603165251855960%Z.
Proof. vm_compute. reflexivity. Qed.
Example base_enc : bytes_to_hex (encode_point B) = "5866666666666666666666666666666666666666666666666666666666666666".
Proof. vm_compute. reflexivity. Qed.

Definition ok_pk (v : vec) : bool := String.eqb (bytes_to_hex (public_key (hex (sk v)))) (pk v).
Definition ok_sign (v : vec) : bool := String.eqb (bytes_to_hex (sign (hex (sk v)) (hex (msg v)))) (sg v).
Definition ok_verify (v : vec) : bool := verify (hex (pk v)) (hex (msg v)) (hex (sg v)).
Definition ok_strict (v : vec) : bool := verify_strict (hex (pk v)) (hex (msg v)) (hex (sg v)).

Example pk_t1 : ok_pk t1 = true.  Proof. vm_compute. reflexivity. Qed.
Example pk_t2 : ok_pk t2 = true.  Proof. vm_compute. reflexivity. Qed.
Example pk_t3 : ok_pk t3 = true.  Proof. vm_compute. reflexivity. Qed.
Example pk_tsha : ok_pk t_sha = true.  Proof. vm_compute. reflexivity. Qed.

Example sign_t1 : ok_sign t1 = true.  Proof. vm_compute. reflexivity. Qed.
Example sign_t2 : ok_sign t2 = true.  Proof. vm_compute. reflexivity. Qed.
Example sign_t3 : ok_sign t3 = true.  Proof. vm_compute. reflexivity. Qed.
Example sign_tsha : ok_sign t_sha = true.  Proof. vm_compute. reflexivity. Qed.

Example verify_t1 : ok_verify t1 = true.  Proof. vm_compute. reflexivity. Qed.
Example verify_t2 : ok_verify t2 = true.  Proof. vm_compute. reflexivity. Qed.
Example verify_t3 : ok_verify t3 = true.  Proof. vm_compute. reflexivity. Qed.
Example verify_tsha : ok_verify t_sha = true.  Proof. vm_compute. reflexivity. Qed.
Example strict_t1 : ok_strict t1 = true.  Proof. vm_compute. reflexivity. Qed.
Example strict_t2 : ok_strict t2 = true.  Proof. vm_compute. reflexivity. Qed.
Example strict_t3 : ok_strict t3 = true.  Proof. vm_compute. reflexivity. Qed.
Example strict_tsha : ok_strict t_sha = true.  Proof. vm_compute. reflexivity. Qed.

(** Refus : message modifié, signature modifiée (R, puis S), clé modifiée, S >= L, mauvaise longueur. *)
Example reject_msg : verify (hex (pk t2)) (hex "73") (hex (sg t2)) = false.
Proof. vm_compute. reflexivity. Qed.
Example reject_R : verify (hex (pk t2)) (hex (msg t2))
  (hex "93a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00") = false.
Proof. vm_compute. reflexivity. Qed.
Example reject_S : verify (hex (pk t2)) (hex (msg t2))
  (hex "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c01") = false.
Proof. vm_compute. reflexivity. Qed.
Example reject_pk : verify (hex "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660d") (hex (msg t2)) (hex (sg t2)) = false.
Proof. vm_compute. reflexivity. Qed.
(** S + L (non canonique, même classe modulo L) : doit être refusé. *)
Example reject_S_plus_L : verify (hex (pk t2)) (hex (msg t2))
  (hex "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da" ++ Z_to_le (le_to_Z (hex "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00") + L) 32) = false.
Proof. vm_compute. reflexivity. Qed.
Example reject_len : verify (hex (pk t2)) (hex (msg t2)) (hex "92a009") = false.
Proof. vm_compute. reflexivity. Qed.
