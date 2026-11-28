(** Vecteurs ChaCha20 : RFC 8439 §2.1.1 (ronde quart), §2.3.2 (bloc), §2.4.2 (chiffrement). *)
From Stdlib Require Import ZArith String List.
From AizelinSB Require Import Hex ChaCha20.
Open Scope string_scope.

Example quarter_rfc :
  quarter (0x11111111%Z, 0x01020304%Z, 0x9b8d6f43%Z, 0x01234567%Z)
  = (0xea2a92f4%Z, 0xcb1cf8ce%Z, 0x4581472e%Z, 0x5881c4bb%Z).
Proof. vm_compute. reflexivity. Qed.

Definition key_rfc : list Z := hex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f".

Example block_rfc :
  bytes_to_hex (chacha20_block key_rfc 1%Z (hex "000000090000004a00000000")) =
  "10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4ed2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e".
Proof. vm_compute. reflexivity. Qed.

Example encrypt_rfc :
  bytes_to_hex (chacha20_encrypt key_rfc 1%Z (hex "000000000000004a00000000")
    (ascii_bytes "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.")) =
  "6e2e359a2568f98041ba0728dd0d6981e97e7aec1d4360c20a27afccfd9fae0bf91b65c5524733ab8f593dabcd62b3571639d624e65152ab8f530c359f0861d807ca0dbf500d6a6156a38e088a22b65e52bc514d16ccf806818ce91ab77937365af90bbf74a35be6b40b8eedf2785e42874d".
Proof. vm_compute. reflexivity. Qed.

(** Le chiffrement est son propre inverse sur ces vecteurs. *)
Example encrypt_involutif :
  let n := hex "000000000000004a00000000" in
  let m := ascii_bytes "Ladies and Gentlemen of the class of '99" in
  chacha20_encrypt key_rfc 1%Z n (chacha20_encrypt key_rfc 1%Z n m) = m.
Proof. vm_compute. reflexivity. Qed.
