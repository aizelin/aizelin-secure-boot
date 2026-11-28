(** Remplissage à 16 octets de l'AEAD : le calcul de Poly1305 sur [l ++ pad16 l] se fait par blocs entiers puis un dernier bloc complété de zéros. *)
From Stdlib Require Import ZArith List Lia.
From AizelinSB Require Import ChaCha20 Poly1305.
From AizelinSBProofs Require Import Poly1305Lists.
Import ListNotations.
Module A := AizelinSB.ChaCha20.
Module P := AizelinSB.Poly1305.

Lemma chunk_app16 : forall q (X Y : list Z), length X = (16 * q)%nat -> A.chunk 16 (X ++ Y) = A.chunk 16 X ++ A.chunk 16 Y.
Proof.
  induction q as [|q IH]; intros X Y H.
  - destruct X; [reflexivity | cbn in H; lia].
  - assert (Hne : X <> []) by (intro E; subst; cbn in H; lia).
    assert (Hne' : X ++ Y <> []) by (intro E; apply Hne; destruct X; [reflexivity | discriminate]).
    rewrite (chunk_cons 16 (X ++ Y) ltac:(lia) Hne'), (chunk_cons 16 X ltac:(lia) Hne).
    rewrite firstn_app, skipn_app.
    replace (16 - length X)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r, skipn_O. cbn [app].
    f_equal. rewrite (IH (skipn 16 X) Y) by (rewrite length_skipn; lia). reflexivity.
Qed.

Lemma chunk_one (T : list Z) : length T = 16%nat -> A.chunk 16 T = [T].
Proof.
  intro H. assert (Hne : T <> []) by (intro E; subst; cbn in H; lia).
  rewrite (chunk_cons 16 T ltac:(lia) Hne). rewrite firstn_all2 by lia. rewrite skipn_all2 by lia. reflexivity.
Qed.

Lemma fold_pad (r : Z) (L : list Z) a :
  fold_left (acc_step r) (A.chunk 16 (L ++ P.pad16 L)) a
  = if Nat.eqb (length L mod 16) 0 then fold_left (acc_step r) (A.chunk 16 L) a
    else acc_step r (fold_left (acc_step r) (A.chunk 16 (firstn (length L - length L mod 16) L)) a)
           (skipn (length L - length L mod 16) L ++ repeat 0 (16 - length L mod 16)).
Proof.
  destruct (Nat.eqb_spec (length L mod 16) 0) as [H0|Hn0].
  - unfold P.pad16. rewrite H0. cbn. rewrite app_nil_r. reflexivity.
  - set (full := (length L - length L mod 16)%nat).
    assert (Hfull : length (firstn full L) = (16 * (length L / 16))%nat).
    { rewrite length_firstn. pose proof (Nat.div_mod_eq (length L) 16). subst full. lia. }
    assert (HP : P.pad16 L = repeat 0 (16 - length L mod 16)).
    { unfold P.pad16. f_equal. pose proof (Nat.mod_upper_bound (length L) 16 ltac:(lia)).
      replace ((16 - length L mod 16) mod 16)%nat with (16 - length L mod 16)%nat; [reflexivity|].
      symmetry. apply Nat.mod_small. lia. }
    rewrite HP. rewrite <- (firstn_skipn full L) at 1. rewrite <- app_assoc.
    rewrite (chunk_app16 (length L / 16) (firstn full L) (skipn full L ++ repeat 0 (16 - length L mod 16))) by exact Hfull.
    rewrite (chunk_one (skipn full L ++ repeat 0 (16 - length L mod 16))).
    + rewrite fold_left_app. cbn [fold_left]. reflexivity.
    + rewrite length_app, length_skipn, repeat_length. subst full. pose proof (Nat.mod_upper_bound (length L) 16 ltac:(lia)). pose proof (Nat.mod_le (length L) 16 ltac:(lia)). lia.
Qed.

Lemma xor_zero_r : forall (X : list Z) n, (length X <= n)%nat -> A.xor_bytes X (repeat 0 n) = X.
Proof.
  induction X as [|x X IH]; intros n H; cbn in H.
  - destruct n; reflexivity.
  - destruct n as [|n]; [lia|]. cbn. rewrite IH by lia. f_equal. apply Z.lxor_0_r.
Qed.

Lemma skipn_repeat' {A} (x : A) : forall n m, skipn n (repeat x m) = repeat x (m - n).
Proof. induction n as [|n IH]; intros [|m]; cbn; auto. Qed.

Lemma firstn_repeat' {A} (x : A) : forall n m, firstn n (repeat x m) = repeat x (Nat.min n m).
Proof. induction n as [|n IH]; intros [|m]; cbn; auto. rewrite IH. reflexivity. Qed.

Lemma le8_small (x : Z) : 0 <= x < 2 ^ 32 ->
  A.Z_to_le x 8 = [x mod 256; (x / 2 ^ 8) mod 256; (x / 2 ^ 16) mod 256; (x / 2 ^ 24) mod 256; 0; 0; 0; 0].
Proof.
  intro H. cbn [A.Z_to_le].
  assert (E1 : x / 256 = x / 2 ^ 8) by reflexivity.
  assert (E2 : x / 256 / 256 = x / 2 ^ 16) by (rewrite Z.div_div by lia; reflexivity).
  assert (E3 : x / 256 / 256 / 256 = x / 2 ^ 24) by (rewrite Z.div_div by lia; rewrite Z.div_div by lia; reflexivity).
  assert (E4 : x / 256 / 256 / 256 / 256 = 0) by (rewrite Z.div_div by lia; rewrite Z.div_div by lia; rewrite Z.div_div by lia; apply Z.div_small; change (256 * 256 * 256 * 256) with (2 ^ 32); lia).
  rewrite E4, E3, E2, E1.
  replace (0 / 256) with 0 by reflexivity. cbn. reflexivity.
Qed.
