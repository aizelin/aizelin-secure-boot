(** Jalon 4 : les modèles Gallina de [Ed25519Point] calculent exactement [Ed25519.padd] (valeurs entières égales). *)
From Stdlib Require Import ZArith Lia Zmod.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
From AizelinSB Require Import Ed25519.
From AizelinSBProofs Require Import Ed25519Point.
Local Open Scope Z_scope.

Local Notation u := Zmod.unsigned (only parsing).
Local Notation F := (Zmod Ed25519.p) (only parsing).

Add Ring Fp_ring : (Zmod.ring_theory Ed25519.p) (morphism (Zmod.ring_morph Ed25519.p), constants [Zmod.is_constant]).

Lemma uadd (a b : F) : u (a + b)%Zmod = fadd (u a) (u b).
Proof. unfold fadd. apply Zmod.unsigned_add. Qed.
Lemma usub (a b : F) : u (a - b)%Zmod = fsub (u a) (u b).
Proof. unfold fsub. apply Zmod.unsigned_sub. Qed.
Lemma umul (a b : F) : u (a * b)%Zmod = fmul (u a) (u b).
Proof. unfold fmul. apply Zmod.unsigned_mul. Qed.
Lemma fmul2 a : fmul 2 a = fadd a a.
Proof. unfold fmul, fadd. f_equal. lia. Qed.

Ltac close4 :=
  lazymatch goal with
  | |- (Zmod.unsigned ?a, Zmod.unsigned ?b, Zmod.unsigned ?c, Zmod.unsigned ?e) = (Zmod.unsigned ?a2, Zmod.unsigned ?b2, Zmod.unsigned ?c2, Zmod.unsigned ?e2) =>
    replace a with a2 by ring; replace b with b2 by ring; replace c with c2 by ring; replace e with e2 by ring; reflexivity
  end.

Definition uP (X Y Z T : F) : point := (u X, u Y, u Z, u T).

(** Opérande « en cache » de [ge_add] : K = 2·d·T. *)
Theorem ge_add_padd (Dc X1 Y1 Z1 T1 X2 Y2 Z2 T2 K2 X3 Y3 Z3 T3 : F) :
  u Dc = d -> K2 = ((T2 + T2) * Dc)%Zmod ->
  ge_add_gallina X1 Y1 Z1 T1 X2 Y2 Z2 K2 = \<X3, Y3, Z3, T3\> ->
  uP X3 Y3 Z3 T3 = padd (uP X1 Y1 Z1 T1) (uP X2 Y2 Z2 T2).
Proof.
  intros Hd HK H. subst K2. cbv [ge_add_gallina nlet stack] in H. inversion H; subst; clear H.
  cbv [padd uP]. rewrite !fmul2, <- Hd.
  repeat rewrite <- ?uadd, <- ?usub, <- ?umul.
  close4.
Qed.

Theorem ge_dbl_padd (Dc X1 Y1 Z1 T1 X3 Y3 Z3 T3 : F) :
  u Dc = d ->
  ge_dbl_gallina Dc X1 Y1 Z1 T1 = \<X3, Y3, Z3, T3\> ->
  uP X3 Y3 Z3 T3 = padd (uP X1 Y1 Z1 T1) (uP X1 Y1 Z1 T1).
Proof.
  intros Hd H. cbv [ge_dbl_gallina nlet stack] in H. rewrite !Zmod.pow_2_r in H. inversion H; subst; clear H.
  cbv [padd uP]. rewrite !fmul2, <- Hd.
  repeat rewrite <- ?uadd, <- ?usub, <- ?umul.
  close4.
Qed.

Lemma ge_cache_value (Dc T K : F) : ge_cache_gallina Dc T K = ((T + T) * Dc)%Zmod.
Proof. reflexivity. Qed.

(** Doublement-addition : les récurrences de [pmul]. *)
Lemma pmul_0 P : pmul 0 P = neutral.
Proof. reflexivity. Qed.
Lemma pmul_1 P : pmul 1 P = P.
Proof. reflexivity. Qed.
Lemma pmul_double n P : 0 < n -> pmul (2 * n) P = padd (pmul n P) (pmul n P).
Proof. intros Hn. destruct n as [|n|n]; try lia. reflexivity. Qed.
Lemma pmul_double1 n P : 0 < n -> pmul (2 * n + 1) P = padd (padd (pmul n P) (pmul n P)) P.
Proof. intros Hn. destruct n as [|n|n]; try lia. reflexivity. Qed.

(** Préfixe des bits de poids fort : [k / 2^(i-1) = 2 (k / 2^i) + bit (i-1)]. *)
Lemma div_step k i : 0 < i -> k / 2 ^ (i - 1) = 2 * (k / 2 ^ i) + Z.b2z (Z.testbit k (i - 1)).
Proof.
  intros Hi. rewrite Z.testbit_spec' by lia.
  assert (E : 2 ^ i = 2 ^ (i - 1) * 2) by (replace i with (Z.succ (i - 1)) at 1 by lia; rewrite Z.pow_succ_r by lia; lia).
  rewrite E.
  rewrite <- Z.div_div by lia.
  pose proof (Z.div_mod (k / 2 ^ (i - 1)) 2 ltac:(lia)). lia.
Qed.
