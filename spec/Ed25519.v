(** Ed25519 (pure), RFC 8032 §5.1 : clé publique, signature, vérification. Spécification exécutable par [vm_compute].
    Corps GF(2^255-19) en [Z] réduit ; points en coordonnées étendues (X, Y, Z, T) avec x = X/Z, y = Y/Z, xy = T/Z
    et la formule d'addition complète de §5.1.4 (courbe -x² + y² = 1 + d x² y²). Octets = [Z] dans [0, 256). *)
From Stdlib Require Import ZArith List.
From AizelinSB Require Import Sha512.
Import ListNotations.
Open Scope Z_scope.
Open Scope bool_scope.

Definition p : Z := 2 ^ 255 - 19.
Definition L : Z := 2 ^ 252 + 27742317777372353535851937790883648493.

(** Puissance modulaire : carré-multiplication, récursion structurelle sur [positive]. *)
Fixpoint powmod_pos (b : Z) (e : positive) : Z :=
  match e with
  | xH => b mod p
  | xO e' => let r := powmod_pos b e' in (r * r) mod p
  | xI e' => let r := powmod_pos b e' in (((r * r) mod p) * b) mod p
  end.
Definition powmod (b e : Z) : Z := match e with Zpos e' => powmod_pos b e' | _ => 1 end.

Definition fadd (a b : Z) : Z := (a + b) mod p.
Definition fsub (a b : Z) : Z := (a - b) mod p.
Definition fmul (a b : Z) : Z := (a * b) mod p.
Definition finv (a : Z) : Z := powmod a (p - 2).
Definition fdiv (a b : Z) : Z := fmul a (finv b).

Definition d : Z := fdiv (fsub 0 121665) 121666.
Definition sqrt_m1 : Z := powmod 2 ((p - 1) / 4).

(** Octets petit-boutistes. *)
Fixpoint le_to_Z (bs : list Z) : Z :=
  match bs with [] => 0 | b :: r => b + 256 * le_to_Z r end.
Fixpoint Z_to_le (n : Z) (len : nat) : list Z :=
  match len with O => [] | S m => (n mod 256) :: Z_to_le (n / 256) m end.

Definition point := (Z * Z * Z * Z)%type.

Definition neutral : point := (0, 1, 1, 0).

(** Addition complète (a = -1) : RFC 8032 §5.1.4. *)
Definition padd (P Q : point) : point :=
  let '(X1, Y1, Z1, T1) := P in
  let '(X2, Y2, Z2, T2) := Q in
  let A := fmul (fsub Y1 X1) (fsub Y2 X2) in
  let B := fmul (fadd Y1 X1) (fadd Y2 X2) in
  let C := fmul (fmul (fmul 2 T1) T2) d in
  let D := fmul (fmul 2 Z1) Z2 in
  let E := fsub B A in
  let F := fsub D C in
  let G := fadd D C in
  let H := fadd B A in
  (fmul E F, fmul G H, fmul F G, fmul E H).

(** [k]·P, [k] ≥ 0, doublement-addition de gauche à droite. *)
Fixpoint pmul_pos (k : positive) (P : point) : point :=
  match k with
  | xH => P
  | xO k' => let R := pmul_pos k' P in padd R R
  | xI k' => let R := pmul_pos k' P in padd (padd R R) P
  end.
Definition pmul (k : Z) (P : point) : point :=
  match k with Zpos k' => pmul_pos k' P | _ => neutral end.

Definition peq (P Q : point) : bool :=
  let '(X1, Y1, Z1, _) := P in
  let '(X2, Y2, Z2, _) := Q in
  (fmul X1 Z2 =? fmul X2 Z1) && (fmul Y1 Z2 =? fmul Y2 Z1).

(** Racine d'abscisse (RFC 8032 §5.1.3) : [recover_x y sign] = [Some x] ou [None] si le décodage échoue. *)
Definition recover_x (y : Z) (sign : Z) : option Z :=
  if y >=? p then None else
  let x2 := fdiv (fsub (fmul y y) 1) (fadd (fmul (fmul d y) y) 1) in
  if x2 =? 0 then (if sign =? 1 then None else Some 0) else
  let x := powmod x2 ((p + 3) / 8) in
  let x := if fmul x x =? x2 then x else fmul x sqrt_m1 in
  if negb (fmul x x =? x2) then None
  else Some (if x mod 2 =? sign then x else p - x).

(** Décodage d'un point de 32 octets. *)
Definition decode_point (s : list Z) : option point :=
  let n := le_to_Z s in
  let y := n mod 2 ^ 255 in
  let sign := n / 2 ^ 255 in
  match recover_x y sign with
  | None => None
  | Some x => Some (x, y, 1, fmul x y)
  end.

Definition encode_point (P : point) : list Z :=
  let '(X, Y, Zc, _) := P in
  let zi := finv Zc in
  let x := fmul X zi in
  let y := fmul Y zi in
  Z_to_le (y + 2 ^ 255 * (x mod 2)) 32.

(** Point de base : y = 4/5, x pair. *)
Definition By : Z := fdiv 4 5.
Definition Bx : Z := match recover_x By 0 with Some x => x | None => 0 end.
Definition B : point := (Bx, By, 1, fmul Bx By).

(** Hachage de la clé secrète : (a, préfixe) selon §5.1.5. *)
Definition secret_scalar (sk : list Z) : Z :=
  let n := le_to_Z (take 32 (sha512 sk)) in
  (Z.land n (2 ^ 254 - 8)) + 2 ^ 254.

Definition secret_prefix (sk : list Z) : list Z := drop 32 (sha512 sk).

Definition public_key (sk : list Z) : list Z :=
  encode_point (pmul (secret_scalar sk) B).

Definition sign (sk msg : list Z) : list Z :=
  let a := secret_scalar sk in
  let A := public_key sk in
  let r := le_to_Z (sha512 (secret_prefix sk ++ msg)) mod L in
  let R := encode_point (pmul r B) in
  let k := le_to_Z (sha512 (R ++ A ++ msg)) mod L in
  let S := (r + k * a) mod L in
  R ++ Z_to_le S 32.

(** Vérification (§5.1.7) : [verify pk msg sig] pour [pk] de 32 octets et [sig] de 64 octets.
    Équation de groupe avec cofacteur : [8][S]B = [8]R + [8][k]A. *)
Definition verify (pk msg sg : list Z) : bool :=
  if negb (Nat.eqb (length pk) 32%nat && Nat.eqb (length sg) 64%nat) then false else
  match decode_point pk, decode_point (take 32 sg) with
  | Some A, Some R =>
      let S := le_to_Z (drop 32 sg) in
      if S >=? L then false else
      let k := le_to_Z (sha512 (take 32 sg ++ pk ++ msg)) mod L in
      peq (pmul 8 (pmul S B)) (pmul 8 (padd R (pmul k A)))
  | _, _ => false
  end.

(** Variante sans cofacteur : [S]B = R + [k]A (suffisante selon la RFC, plus stricte). *)
Definition verify_strict (pk msg sg : list Z) : bool :=
  if negb (Nat.eqb (length pk) 32%nat && Nat.eqb (length sg) 64%nat) then false else
  match decode_point pk, decode_point (take 32 sg) with
  | Some A, Some R =>
      let S := le_to_Z (drop 32 sg) in
      if S >=? L then false else
      let k := le_to_Z (sha512 (take 32 sg ++ pk ++ msg)) mod L in
      peq (pmul S B) (padd R (pmul k A))
  | _, _ => false
  end.
