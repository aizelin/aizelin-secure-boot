(** ChaCha20 (RFC 8439 §2.1–2.4) : ronde quart, bloc, chiffrement. Les mots sont des [Z] dans [0, 2^32), les octets des [Z] dans [0, 256). *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Open Scope Z_scope.

Definition M32 : Z := 2^32.
Definition add32 (a b : Z) : Z := (a + b) mod M32.
(** Rotation à gauche de [n] bits (0 < n < 32) d'un mot de 32 bits. *)
Definition rotl32 (a : Z) (n : Z) : Z := (Z.shiftl a n + Z.shiftr a (32 - n)) mod M32.

(** Octets <-> mots, petit-boutiste. *)
Fixpoint le_to_Z (l : list Z) : Z :=
  match l with [] => 0 | b :: r => b + 256 * le_to_Z r end.
Fixpoint Z_to_le (x : Z) (n : nat) : list Z :=
  match n with O => [] | S n' => (x mod 256) :: Z_to_le (x / 256) n' end.

Fixpoint chunks (k : nat) (fuel : nat) (l : list Z) : list (list Z) :=
  match fuel with
  | O => []
  | S f => match l with [] => [] | _ => firstn k l :: chunks k f (skipn k l) end
  end.
Definition chunk (k : nat) (l : list Z) : list (list Z) := chunks k (length l) l.

(** Ronde quart (§2.1). *)
Definition quarter (s : Z * Z * Z * Z) : Z * Z * Z * Z :=
  let '(a, b, c, d) := s in
  let a := add32 a b in let d := Z.lxor d a in let d := rotl32 d 16 in
  let c := add32 c d in let b := Z.lxor b c in let b := rotl32 b 12 in
  let a := add32 a b in let d := Z.lxor d a in let d := rotl32 d 8 in
  let c := add32 c d in let b := Z.lxor b c in let b := rotl32 b 7 in
  (a, b, c, d).

Definition set_nth (l : list Z) (i : nat) (v : Z) : list Z :=
  firstn i l ++ [v] ++ skipn (S i) l.

Definition quarterround (x y z t : nat) (st : list Z) : list Z :=
  let '(a, b, c, d) := quarter (nth x st 0, nth y st 0, nth z st 0, nth t st 0) in
  set_nth (set_nth (set_nth (set_nth st x a) y b) z c) t d.

(** Double ronde (§2.3.1) : quatre rondes de colonnes puis quatre de diagonales. *)
Definition double_round (st : list Z) : list Z :=
  let st := quarterround 0 4 8 12 st in
  let st := quarterround 1 5 9 13 st in
  let st := quarterround 2 6 10 14 st in
  let st := quarterround 3 7 11 15 st in
  let st := quarterround 0 5 10 15 st in
  let st := quarterround 1 6 11 12 st in
  let st := quarterround 2 7 8 13 st in
  let st := quarterround 3 4 9 14 st in
  st.

Definition sigma : list Z := (* "expand 32-byte k" *)
  [0x61707865; 0x3320646e; 0x79622d32; 0x6b206574].

(** État initial : constantes, clé (8 mots), compteur (1 mot), nonce (3 mots). *)
Definition chacha_init (key : list Z) (counter : Z) (nonce : list Z) : list Z :=
  sigma ++ map le_to_Z (chunk 4 key) ++ [counter] ++ map le_to_Z (chunk 4 nonce).

(** Bloc de 64 octets (§2.3) : 20 rondes, addition de l'état initial, sérialisation. *)
Definition chacha20_block (key : list Z) (counter : Z) (nonce : list Z) : list Z :=
  let st := chacha_init key counter nonce in
  let ss := Nat.iter 10 double_round st in
  flat_map (fun x => Z_to_le x 4) (map (fun '(s, t) => add32 s t) (combine ss st)).

(** Chiffrement (§2.4) : le bloc [i] du message est xoré avec le bloc de compteur [counter + i]. *)
Fixpoint xor_bytes (a b : list Z) : list Z :=
  match a, b with x :: a', y :: b' => Z.lxor x y :: xor_bytes a' b' | _, _ => [] end.

Definition chacha20_encrypt (key : list Z) (counter : Z) (nonce : list Z) (msg : list Z) : list Z :=
  flat_map (fun '(i, blk) => xor_bytes blk (chacha20_block key (counter + Z.of_nat i) nonce))
           (combine (seq 0 (length (chunk 64 msg))) (chunk 64 msg)).
