(** Octets et chaînes hexadécimales (pour les vecteurs d'essai). Un octet est un [Z] dans [0, 256). *)
From Stdlib Require Import ZArith String Ascii List.
Import ListNotations.
Open Scope Z_scope.
Open Scope bool_scope.

Definition hexval (c : ascii) : Z :=
  let n := Z.of_nat (nat_of_ascii c) in
  if (48 <=? n) && (n <=? 57) then n - 48
  else if (97 <=? n) && (n <=? 102) then n - 87
  else if (65 <=? n) && (n <=? 70) then n - 55
  else 0.

(** Les espaces et retours à la ligne sont ignorés. *)
Fixpoint hex_to_bytes_aux (s : string) (pending : option Z) : list Z :=
  match s with
  | EmptyString => []
  | String c r =>
      if Nat.eqb (nat_of_ascii c) 32 then hex_to_bytes_aux r pending
      else match pending with
           | None => hex_to_bytes_aux r (Some (hexval c))
           | Some h => (h * 16 + hexval c) :: hex_to_bytes_aux r None
           end
  end.

Definition hex (s : string) : list Z := hex_to_bytes_aux s None.

Definition hexdigit (n : Z) : ascii :=
  ascii_of_nat (Z.to_nat (if n <? 10 then 48 + n else 87 + n)).

Definition byte_to_hex (b : Z) : string :=
  String (hexdigit (b / 16)) (String (hexdigit (b mod 16)) EmptyString).

Fixpoint bytes_to_hex (l : list Z) : string :=
  match l with [] => EmptyString | b :: r => (byte_to_hex b ++ bytes_to_hex r)%string end.

(** Chaîne ASCII → octets. *)
Fixpoint ascii_bytes (s : string) : list Z :=
  match s with EmptyString => [] | String c r => Z.of_nat (nat_of_ascii c) :: ascii_bytes r end.
