(** Jalon 3 : vecteurs d'essai du corps GF(2^255-19) calculés par la spécification [spec/Ed25519.v] sur des valeurs de la
    RFC 8032 (clés publiques des TEST 1, 2, 3 et SHA(abc), ordonnée du point de base, constante d) et des cas limites.
    [Eval vm_compute in lignes] donne, pour chaque couple (a, b), les octets (hex, petit-boutiste) de
    a, b, a+b, a-b, a*b, a², 1/a, calculés dans le corps ; [tools/field/run-tests.sh] les rejoue sur le code RV32IM. *)
From Stdlib Require Import ZArith String List.
From AizelinSB Require Import Hex Ed25519.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition enc (z : Z) : string := bytes_to_hex (Z_to_le z 32).
Definition dec (s : string) : Z := le_to_Z (hex s).

Definition ones : string := "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff".

Definition brutes : list string :=
  [ "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"   (* RFC 8032, TEST 1 : clé publique *)
  ; "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"   (* TEST 2 *)
  ; "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025"   (* TEST 3 *)
  ; "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf"   (* SHA(abc) *)
  ; enc (fdiv 4 5)                                                       (* ordonnée du point de base *)
  ; enc d
  ; enc sqrt_m1
  ; ones                                                                 (* 2^256 - 1, bit 255 effacé : 2^255 - 1, non canonique *)
  ; enc (p - 1)
  ; enc p                                                                (* p : non canonique, vaut 0 *)
  ; enc 0
  ; enc 1 ].

(** Entrées de [from_bytes] : bit 255 effacé (précondition de fiat : valeur < 2^255), comme le fait le décodage de la RFC 8032. *)
Definition entrees : list string := List.map (fun s => enc (dec s mod 2 ^ 255)) brutes.

(** Une ligne par couple : « a b a+b a-b a*b a² 1/a », valeurs réduites dans [0, p). *)
Definition ligne (sa sb : string) : string :=
  let a := dec sa mod p in let b := dec sb mod p in
  sa ++ " " ++ sb ++ " " ++ enc (fadd a b) ++ " " ++ enc (fsub a b) ++ " " ++ enc (fmul a b) ++ " " ++
  enc (fmul a a) ++ " " ++ enc (finv a).

Definition lignes : list string :=
  List.flat_map (fun sa => List.map (fun sb => ligne sa sb) entrees) entrees.

Eval vm_compute in (List.length lignes).
Redirect "field25519-vecteurs" Eval vm_compute in lignes.
