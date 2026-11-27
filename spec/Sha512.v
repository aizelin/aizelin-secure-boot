(** SHA-512, FIPS 180-4 §5.3.5, §6.4. Spécification exécutable par [vm_compute].
    Mots de 64 bits représentés par des [Z] dans [0, 2^64) ; octets = [Z] dans [0, 256).
    Les constantes [K] et [H0] sont calculées depuis leur définition (parties fractionnaires des racines
    cubiques et carrées des premiers nombres premiers, FIPS 180-4 §4.2.3, §5.3.5), non recopiées. *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Open Scope Z_scope.
Open Scope bool_scope.

Definition M64 : Z := 2 ^ 64.
Definition w64 (x : Z) : Z := x mod M64.
Definition addw (x y : Z) : Z := (x + y) mod M64.
Definition rotr (n x : Z) : Z := Z.lor (Z.shiftr x n) (w64 (Z.shiftl x (64 - n))).
Definition shr (n x : Z) : Z := Z.shiftr x n.

Definition Ch x y z := Z.lxor (Z.land x y) (Z.land (Z.lnot x mod M64) z).
Definition Maj x y z := Z.lxor (Z.lxor (Z.land x y) (Z.land x z)) (Z.land y z).
Definition Sigma0 x := Z.lxor (Z.lxor (rotr 28 x) (rotr 34 x)) (rotr 39 x).
Definition Sigma1 x := Z.lxor (Z.lxor (rotr 14 x) (rotr 18 x)) (rotr 41 x).
Definition sigma0 x := Z.lxor (Z.lxor (rotr 1 x) (rotr 8 x)) (shr 7 x).
Definition sigma1 x := Z.lxor (Z.lxor (rotr 19 x) (rotr 61 x)) (shr 6 x).

(** Les 80 premiers nombres premiers. *)
Fixpoint is_prime_aux (n d : Z) (fuel : nat) : bool :=
  match fuel with
  | O => true
  | S f => if d * d >? n then true else if n mod d =? 0 then false else is_prime_aux n (d + 1) f
  end.
Definition is_prime (n : Z) : bool := (2 <=? n) && is_prime_aux n 2 30.

Fixpoint primes_from (n : Z) (cnt : nat) (fuel : nat) : list Z :=
  match cnt, fuel with
  | O, _ => []
  | _, O => []
  | S c, S f => if is_prime n then n :: primes_from (n + 1) c f else primes_from (n + 1) cnt f
  end.
Definition first_primes (cnt : nat) : list Z := primes_from 2 cnt 1000.

(** Racine entière [k]-ième par bissection : le plus grand [r] avec [r^k <= n]. *)
Fixpoint iroot_aux (k n lo hi : Z) (fuel : nat) : Z :=
  match fuel with
  | O => lo
  | S f => if hi - lo <=? 1 then lo
           else let mid := (lo + hi) / 2 in
                if mid ^ k <=? n then iroot_aux k n mid hi f else iroot_aux k n lo mid f
  end.
Definition iroot (k n : Z) : Z := iroot_aux k n 0 (2 ^ 70) 200%nat.

(** H0 : 64 bits de poids faible de floor(sqrt(p) * 2^64) pour les 8 premiers nombres premiers. *)
Definition H0 : list Z := map (fun p => w64 (iroot 2 (p * 2 ^ 128))) (first_primes 8).
(** K : idem avec la racine cubique, 80 premiers nombres premiers. *)
Definition K : list Z := map (fun p => w64 (iroot 3 (p * 2 ^ 192))) (first_primes 80).

(** Remplissage (§5.1.2) : octet 0x80, zéros, longueur en bits sur 128 bits grand-boutiste ; total multiple de 128. *)
Fixpoint repeat_z (x : Z) (n : nat) : list Z := match n with O => [] | S m => x :: repeat_z x m end.

Fixpoint be_bytes (n : Z) (len : nat) : list Z :=   (* [len] octets, grand-boutiste *)
  match len with
  | O => []
  | S m => be_bytes (n / 256) m ++ [n mod 256]
  end.

Definition pad (msg : list Z) : list Z :=
  let l := Z.of_nat (length msg) in
  let zeros := Z.to_nat ((111 - l) mod 128) in
  msg ++ [128] ++ repeat_z 0 zeros ++ be_bytes (8 * l) 16.

Fixpoint be_word (bs : list Z) : Z :=
  match bs with [] => 0 | b :: r => b * 256 ^ Z.of_nat (length r) + be_word r end.

Fixpoint take (n : nat) (l : list Z) : list Z :=
  match n, l with O, _ => [] | _, [] => [] | S m, x :: r => x :: take m r end.
Fixpoint drop (n : nat) (l : list Z) : list Z :=
  match n, l with O, _ => l | _, [] => [] | S m, _ :: r => drop m r end.

Fixpoint words (bs : list Z) (fuel : nat) : list Z :=
  match fuel with
  | O => []
  | S f => match bs with [] => [] | _ => be_word (take 8 bs) :: words (drop 8 bs) f end
  end.

(** Échéancier de messages W[0..79] (§6.4.2) ; [ws] : les 16 premiers mots. *)
Fixpoint schedule (ws : list Z) (n : nat) : list Z :=
  match n with
  | O => ws
  | S m =>
      let l := length ws in
      let w2 := nth (l - 2) ws 0 in let w7 := nth (l - 7) ws 0 in
      let w15 := nth (l - 15) ws 0 in let w16 := nth (l - 16) ws 0 in
      schedule (ws ++ [addw (addw (sigma1 w2) w7) (addw (sigma0 w15) w16)]) m
  end.

Definition state := (Z * Z * Z * Z * Z * Z * Z * Z)%type.

Definition round (s : state) (k w : Z) : state :=
  let '(a, b, c, d, e, f, g, h) := s in
  let t1 := addw (addw (addw h (Sigma1 e)) (addw (Ch e f g) k)) w in
  let t2 := addw (Sigma0 a) (Maj a b c) in
  (addw t1 t2, a, b, c, addw d t1, e, f, g).

Fixpoint rounds (s : state) (ks ws : list Z) : state :=
  match ks, ws with
  | k :: kr, w :: wr => rounds (round s k w) kr wr
  | _, _ => s
  end.

Definition of_list (l : list Z) : state :=
  match l with
  | [a; b; c; d; e; f; g; h] => (a, b, c, d, e, f, g, h)
  | _ => (0, 0, 0, 0, 0, 0, 0, 0)
  end.
Definition to_list (s : state) : list Z :=
  let '(a, b, c, d, e, f, g, h) := s in [a; b; c; d; e; f; g; h].

Definition compress (h : list Z) (block : list Z) : list Z :=
  let w := schedule (words block 16) 64 in
  let s := rounds (of_list h) K w in
  map (fun p => addw (fst p) (snd p)) (combine h (to_list s)).

Fixpoint blocks_fold (h : list Z) (bs : list Z) (fuel : nat) : list Z :=
  match fuel with
  | O => h
  | S f => match bs with [] => h | _ => blocks_fold (compress h (take 128 bs)) (drop 128 bs) f end
  end.

(** Condensat : 64 octets. *)
Definition sha512 (msg : list Z) : list Z :=
  let p := pad msg in
  let h := blocks_fold H0 p (length p) in
  flat_map (fun w => be_bytes w 8) h.
