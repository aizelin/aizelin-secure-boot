(** Lemmes sur la spécification [spec/Sha512.v] (listes de [Z]) : mots d'un bloc, échéancier, rondes. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
From AizelinSB Require Import Sha512.
Open Scope Z_scope.

Lemma take_length n (l : list Z) : length (take n l) = Nat.min n (length l).
Proof. revert l; induction n; intros [|x l]; simpl; auto; rewrite IHn; reflexivity. Qed.

Lemma drop_length n (l : list Z) : length (drop n l) = (length l - n)%nat.
Proof. revert l; induction n; intros [|x l]; simpl; auto; rewrite IHn; reflexivity. Qed.

Lemma take_nth n (l : list Z) i d : (i < n)%nat -> nth i (take n l) d = nth i l d.
Proof. revert l i; induction n; intros [|x l] [|i] H; simpl; try lia; auto. apply IHn; lia. Qed.

Lemma drop_nth n (l : list Z) i d : nth i (drop n l) d = nth (n + i) l d.
Proof. revert l; induction n; intros [|x l]; simpl; auto. destruct i; reflexivity. Qed.

Lemma take_drop_app n (l : list Z) : take n l ++ drop n l = l.
Proof. revert l; induction n; intros [|x l]; simpl; auto; rewrite IHn; reflexivity. Qed.

Lemma drop_add n m (l : list Z) : drop (n + m) l = drop m (drop n l).
Proof. revert l; induction n; intros [|x l]; simpl; auto; destruct m; reflexivity. Qed.

Opaque take drop.

(** Mots d'un bloc : [words] sur [8 * n] octets rend [n] mots, le mot [t] étant les octets [8t .. 8t+7]. *)
Lemma words_length fuel (bs : list Z) :
  (length bs = 8 * fuel)%nat -> length (words bs fuel) = fuel.
Proof.
  revert bs; induction fuel; intros bs H; simpl.
  - reflexivity.
  - destruct bs as [|b r]; [simpl in H; lia|].
    cbn [length]. f_equal. apply IHfuel. rewrite drop_length. cbn [length] in *. lia.
Qed.

Lemma words_nth fuel (bs : list Z) t :
  (length bs = 8 * fuel)%nat -> (t < fuel)%nat ->
  nth t (words bs fuel) 0 = be_word (take 8 (drop (8 * t) bs)).
Proof.
  revert bs t; induction fuel; intros bs t H Ht; [lia|].
  destruct bs as [|b r]; [simpl in H; lia|].
  cbn [words]. destruct t as [|t].
  - cbn [nth]. reflexivity.
  - cbn [nth]. rewrite IHfuel.
    + replace (8 * S t)%nat with (8 + 8 * t)%nat by lia. rewrite drop_add. reflexivity.
    + rewrite drop_length. cbn [length] in *. lia.
    + lia.
Qed.

(** Échéancier : les 16 premiers mots sont ceux du bloc, ensuite la récurrence de §6.4.2. *)
Definition wnext (s : list Z) (l : nat) : Z :=
  addw (addw (sigma1 (nth (l - 2) s 0)) (nth (l - 7) s 0)) (addw (sigma0 (nth (l - 15) s 0)) (nth (l - 16) s 0)).

Lemma schedule_spec n : forall (ws : list Z),
  (16 <= length ws)%nat ->
  length (schedule ws n) = (length ws + n)%nat /\
  (forall i, (i < length ws)%nat -> nth i (schedule ws n) 0 = nth i ws 0) /\
  (forall t, (length ws <= t < length ws + n)%nat -> nth t (schedule ws n) 0 = wnext (schedule ws n) t).
Proof.
  induction n; intros ws Hl; cbn [schedule].
  - split; [lia|split; [auto|intros; lia]].
  - set (w := addw (addw (sigma1 (nth (length ws - 2) ws 0)) (nth (length ws - 7) ws 0))
                   (addw (sigma0 (nth (length ws - 15) ws 0)) (nth (length ws - 16) ws 0))).
    destruct (IHn (ws ++ [w]) ltac:(rewrite length_app; cbn [length]; lia)) as (IH1 & IH2 & IH3).
    rewrite length_app in IH1. cbn [length] in IH1.
    split; [lia|split].
    + intros i Hi. rewrite IH2 by (rewrite length_app; cbn [length]; lia). rewrite app_nth1 by lia. reflexivity.
    + intros t Ht. destruct (Nat.eq_dec t (length ws)) as [->|Hne].
      * rewrite IH2 by (rewrite length_app; cbn [length]; lia).
        rewrite app_nth2 by lia. replace (length ws - length ws)%nat with 0%nat by lia. cbn [nth].
        unfold wnext. subst w.
        rewrite !IH2 by (rewrite length_app; cbn [length]; lia).
        rewrite !app_nth1 by lia. reflexivity.
      * apply IH3. rewrite length_app. cbn [length]. lia.
Qed.

(** Rondes : l'état après [j + 1] rondes. *)
Lemma rounds_app s ks1 ws1 ks2 ws2 :
  length ks1 = length ws1 -> rounds s (ks1 ++ ks2) (ws1 ++ ws2) = rounds (rounds s ks1 ws1) ks2 ws2.
Proof.
  revert s ws1; induction ks1; intros s ws1 H; destruct ws1 as [|w ws1]; simpl in H; try discriminate; simpl.
  - reflexivity.
  - apply IHks1. lia.
Qed.

Lemma firstn_snoc (l : list Z) j d : (j < length l)%nat -> firstn (S j) l = firstn j l ++ [nth j l d].
Proof. revert l; induction j; intros [|x l] H; simpl in *; try lia; auto. f_equal. apply IHj. lia. Qed.

Lemma rounds_snoc s (ks ws : list Z) j :
  (j < length ks)%nat -> (j < length ws)%nat ->
  rounds s (firstn (S j) ks) (firstn (S j) ws) = round (rounds s (firstn j ks) (firstn j ws)) (nth j ks 0) (nth j ws 0).
Proof.
  intros Hk Hw.
  rewrite (firstn_snoc ks j 0 Hk), (firstn_snoc ws j 0 Hw).
  rewrite rounds_app by (rewrite !length_firstn; lia). reflexivity.
Qed.

Lemma take_firstn n (l : list Z) : take n l = firstn n l.
Proof. revert l; induction n; intros [|x l]; simpl; auto; rewrite IHn; reflexivity. Qed.

Lemma drop_skipn n (l : list Z) : drop n l = skipn n l.
Proof. revert l; induction n; intros [|x l]; simpl; auto. Qed.
