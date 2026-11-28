(** Jalon 4 : vecteurs d'essai calculés par la spécification [spec/Ed25519.v] (RFC 8032 §7.1) pour [ge_decode], [ge_smul]
    et [sc_reduce] ; [tools/ed25519/run-tests.sh] les rejoue sur l'image RV32IM produite par le compilateur de bedrock2.
    Lignes : « C d sqrt(-1) », « D entrée ok X Y Z T », « M k X Y Z T X' Y' Z' T' » ([k]P = P'), « R n h h mod ℓ ». *)
From Stdlib Require Import ZArith String List.
From AizelinSB Require Import Hex Sha512 Ed25519.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition enc (z : Z) : string := bytes_to_hex (Z_to_le z 32).
Definition encP (P : point) : string :=
  let '(X, Y, Z, T) := P in enc X ++ " " ++ enc Y ++ " " ++ enc Z ++ " " ++ enc T.
Definition zero4 : string := encP (0, 0, 0, 0).

Definition pks : list string :=
  [ "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
  ; "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"
  ; "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025"
  ; "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf" ].
Definition msgs : list string :=
  [ ""; "72"; "af82"
  ; "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f" ].
Definition sigs : list string :=
  [ "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
  ; "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
  ; "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a"
  ; "dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b58909351fc9ac90b3ecfdfbc7c66431e0303dca179c138ac17ad9bef1177331a704" ].

Definition Rpart (s : string) : string := bytes_to_hex (take 32 (hex s)).
Definition Spart (s : string) : string := bytes_to_hex (drop 32 (hex s)).
Definition ones : string := "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff".
Definition zeros : string := enc 0.
Definition onez : string := enc 1.

(** Entrées de décodage : clés publiques, parties R des signatures, point de base, cas refusés ou limites. *)
Definition dins : list string :=
  pks ++ List.map Rpart sigs ++
  [ "5866666666666666666666666666666666666666666666666666666666666666"       (* B *)
  ; onez                                                                     (* neutre (0, 1) *)
  ; bytes_to_hex (Z_to_le (1 + 2 ^ 255) 32)                                  (* y = 1, signe 1 : x = 0 refusé *)
  ; enc p                                                                    (* y = p : non canonique *)
  ; ones                                                                     (* y = 2^255 - 1 : non canonique *)
  ; enc 2; enc 3; enc 4; enc (p - 1); enc (p - 2) ].

Definition dline (s : string) : string :=
  "D " ++ s ++ " " ++ match decode_point (hex s) with Some P => "1 " ++ encP P | None => "0 " ++ zero4 end.

Definition pointA : point := match decode_point (hex (List.hd "" pks)) with Some P => P | None => neutral end.

Definition mline (k : string) (P : point) : string :=
  "M " ++ k ++ " " ++ encP P ++ " " ++ encP (pmul (le_to_Z (hex k)) P).

Definition hk (i : nat) : string :=
  bytes_to_hex (sha512 (take 32 (hex (List.nth i sigs "")) ++ hex (List.nth i pks "") ++ hex (List.nth i msgs ""))).

Definition kred (h : string) : string := enc (le_to_Z (hex h) mod L).

Definition mlines : list string :=
  List.map (fun s => mline (Spart s) B) sigs ++
  List.map (fun i => mline (kred (hk i)) pointA) [0; 1; 2; 3]%nat ++
  [ mline zeros B; mline onez B; mline ones B; mline (enc L) B; mline (enc (L - 1)) pointA ].

(** Réduction modulo ℓ : 64 octets (hachés du TEST, extrêmes) et 32 octets (S des signatures, S = ℓ, ℓ - 1). *)
Definition rline (h : string) : string := "R " ++ h ++ " " ++ kred h.

Definition rlines : list string :=
  List.map (fun i => rline (hk i)) [0; 1; 2; 3]%nat ++
  [ rline (ones ++ ones); rline (zeros ++ zeros) ] ++
  List.map (fun s => rline (Spart s)) sigs ++
  [ rline (enc L); rline (enc (L - 1)); rline ones ].

Definition clines : list string := [ "C " ++ enc d ++ " " ++ enc sqrt_m1 ].

Definition lignes4 : list string := clines ++ List.map dline dins ++ mlines ++ rlines.

Eval vm_compute in (List.length lignes4).
Redirect "ed25519-j4-vecteurs" Eval vm_compute in lignes4.
