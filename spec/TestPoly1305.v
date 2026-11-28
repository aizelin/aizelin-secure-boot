(** Vecteurs Poly1305 (RFC 8439 §2.5.2) et AEAD (§2.8.2), et rejet d'un tag altéré. *)
From Stdlib Require Import ZArith String List.
From AizelinSB Require Import Hex ChaCha20 Poly1305.
Open Scope string_scope.

Example poly1305_rfc :
  bytes_to_hex (poly1305 (hex "85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b")
                         (ascii_bytes "Cryptographic Forum Research Group"))
  = "a8061dc1305136c6c22b8baf0c0127a9".
Proof. vm_compute. reflexivity. Qed.

Definition pt_rfc := ascii_bytes "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.".
Definition key_aead := hex "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f".
Definition nonce_aead := hex "070000004041424344454647".
Definition aad_aead := hex "50515253c0c1c2c3c4c5c6c7".
Definition ct_aead := hex "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc3ff4def08e4b7a9de576d26586cec64b6116".
Definition tag_aead := hex "1ae10b594f09e26a7e902ecbd0600691".

Example aead_seal_rfc :
  let '(ct, tag) := aead_seal key_aead nonce_aead aad_aead pt_rfc in
  ct = ct_aead /\ tag = tag_aead.
Proof. vm_compute. split; reflexivity. Qed.

Example aead_open_rfc : aead_open key_aead nonce_aead aad_aead ct_aead tag_aead = Some pt_rfc.
Proof. vm_compute. reflexivity. Qed.

Example aead_open_tag_altere :
  aead_open key_aead nonce_aead aad_aead ct_aead (hex "1ae10b594f09e26a7e902ecbd0600690") = None.
Proof. vm_compute. reflexivity. Qed.
