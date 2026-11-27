(** Prédicats mémoire : tableaux de mots de 64 bits (paires haut/bas de 32 bits) et d'octets. *)
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require Import bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia.
Import ListNotations.
From AizelinSB Require Import Sha512 Sha512Bits.
Local Open Scope Z_scope.

Definition setnth {A : Type} (i : nat) (x : A) (l : list A) : list A := firstn i l ++ x :: skipn (S i) l.

Lemma setnth_length {A} i (x : A) l : (i < length l)%nat -> length (setnth i x l) = length l.
Proof. intros H. unfold setnth. rewrite length_app. cbn [length]. rewrite length_firstn, length_skipn. lia. Qed.

Lemma nth_setnth_same {A} i (x d : A) l : (i < length l)%nat -> nth i (setnth i x l) d = x.
Proof.
  intros H. unfold setnth. rewrite app_nth2 by (rewrite length_firstn; lia).
  rewrite length_firstn, Nat.min_l by lia. replace (i - i)%nat with 0%nat by lia. reflexivity.
Qed.

Lemma nth_setnth_other {A} i j (x d : A) l : (i < length l)%nat -> i <> j -> nth j (setnth i x l) d = nth j l d.
Proof.
  intros Hi H. unfold setnth. destruct (Nat.lt_ge_cases j i).
  - rewrite app_nth1 by (rewrite length_firstn; lia). rewrite nth_firstn. destruct (j <? i)%nat eqn:E; [reflexivity|apply Nat.ltb_ge in E; lia].
  - rewrite app_nth2 by (rewrite length_firstn; lia).
    rewrite length_firstn, Nat.min_l by lia.
    replace (j - i)%nat with (S (j - i - 1)) by lia. cbn [nth].
    rewrite nth_skipn. f_equal. lia.
Qed.

Lemma hd_skipn_nth {A} (d : A) i l : hd d (skipn i l) = nth i l d.
Proof. revert l; induction i; intros [|x l]; simpl; auto. Qed.

Section Mem.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.

  Definition pairw (a : word) (p : word * word) : mem -> Prop :=
    sep (scalar32 a (fst p)) (scalar32 (Zmod.add a (bits.of_Z 32 4)) (snd p)).
  Definition parr (a : word) (l : list (word * word)) : mem -> Prop := array pairw (bits.of_Z 32 8) a l.

  Definition pa (a : word) (i : nat) : word := Zmod.add a (bits.of_Z 32 (8 * Z.of_nat i)).

  Definition pframe (a : word) (ps : list (word * word)) (i : nat) : mem -> Prop :=
    sep (parr a (firstn i ps)) (parr (Zmod.add (pa a i) (bits.of_Z 32 8)) (skipn (S i) ps)).

  Lemma parr_get (a : word) (ps : list (word * word)) (i : nat) (d : word * word) (H : (i < length ps)%nat) :
    Lift1Prop.iff1 (parr a ps) (sep (pairw (pa a i) (nth i ps d)) (pframe a ps i)).
  Proof.
    unfold parr, pframe, pa.
    pose proof (array_index_nat_inbounds (default := d) pairw (bits.of_Z 32 8) ps a i H) as E.
    rewrite bits.unsigned_of_Z_small in E by (cbn; lia).
    rewrite E. rewrite hd_skipn_nth.
    unfold parr. cancel.
  Qed.

  Lemma parr_set (a : word) (ps : list (word * word)) (i : nat) (x : word * word) (H : (i < length ps)%nat) :
    Lift1Prop.iff1 (parr a (setnth i x ps)) (sep (pairw (pa a i) x) (pframe a ps i)).
  Proof.
    unfold parr, pframe, pa, setnth.
    rewrite (array_append pairw (bits.of_Z 32 8) (firstn i ps) (x :: skipn (S i) ps) a).
    rewrite array_cons. rewrite length_firstn, Nat.min_l by lia.
    rewrite bits.unsigned_of_Z_small by (cbn; lia).
    cancel. unfold parr. cancel.
  Qed.


  Lemma addr_add (a : word) (x y : Z) :
    Zmod.add (Zmod.add a (bits.of_Z 32 x)) (bits.of_Z 32 y) = Zmod.add a (bits.of_Z 32 (x + y)).
  Proof.
    apply Zmod.unsigned_inj. rewrite !Zmod.unsigned_add, !bits.unsigned_of_Z.
    repeat (first [rewrite Z.add_mod_idemp_r by lia | rewrite Z.add_mod_idemp_l by lia]).
    f_equal. lia.
  Qed.

  (** Deux fenêtres de 4 octets à l'offset [k] (puis [k + 4]) d'un tableau d'octets. *)
  Lemma bytes_chunk2 (a : word) (bs : list Byte.byte) (k : nat) (H : (k + 8 <= length bs)%nat) :
    Lift1Prop.iff1 (array ptsto (bits.of_Z 32 1) a bs)
      (sep (array ptsto (bits.of_Z 32 1) (Zmod.add a (bits.of_Z 32 (Z.of_nat k))) (firstn 4 (skipn k bs)))
      (sep (array ptsto (bits.of_Z 32 1) (Zmod.add a (bits.of_Z 32 (Z.of_nat k + 4))) (firstn 4 (skipn (k + 4) bs)))
      (sep (array ptsto (bits.of_Z 32 1) a (firstn k bs))
           (array ptsto (bits.of_Z 32 1) (Zmod.add a (bits.of_Z 32 (Z.of_nat k + 8))) (skipn (k + 8) bs))))).
  Proof.
    assert (E: bs = firstn k bs ++ (firstn 4 (skipn k bs) ++ (firstn 4 (skipn (k + 4) bs) ++ skipn (k + 8) bs))).
    { assert (e1: skipn (k + 4) bs = skipn 4 (skipn k bs)) by (rewrite skipn_skipn; f_equal; lia).
      assert (e2: skipn (k + 8) bs = skipn 4 (skipn 4 (skipn k bs))) by (rewrite !skipn_skipn; f_equal; lia).
      rewrite e1, e2. rewrite (firstn_skipn 4 (skipn 4 (skipn k bs))). rewrite (firstn_skipn 4 (skipn k bs)).
      rewrite firstn_skipn. reflexivity. }
    assert (Lk: length (firstn k bs) = k) by (rewrite length_firstn; lia).
    assert (L1: length (firstn 4 (skipn k bs)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
    assert (L2: length (firstn 4 (skipn (k + 4) bs)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
    assert (Hu: Zmod.unsigned (bits.of_Z 32 1) = 1) by (apply bits.unsigned_of_Z_small; lia).
    pattern bs at 1. rewrite E.
    rewrite !array_append. rewrite Lk, L1, L2, Hu.
    rewrite !Z.mul_1_l.
    rewrite !addr_add.
    replace (Z.of_nat k + Z.of_nat 4 + Z.of_nat 4) with (Z.of_nat k + 8) by (simpl; lia).
    replace (Z.of_nat k + Z.of_nat 4) with (Z.of_nat k + 4) by (simpl; lia).
    cancel.
  Qed.


  (** Les deux moitiés d'un élément du tableau, avec le reste. *)
  Lemma parr_scalars (m : mem) (a : word) (ps : list (word * word)) R (i : nat) (d : word * word) :
    (parr a ps * R)%sep m -> (i < length ps)%nat ->
    (scalar32 (pa a i) (fst (nth i ps d)) * (scalar32 (Zmod.add (pa a i) (bits.of_Z 32 4)) (snd (nth i ps d)) *
      (pframe a ps i * R)))%sep m.
  Proof.
    intros H Hi. seprewrite_in (parr_get a ps i d Hi) H. unfold pairw in H. ecancel_assumption.
  Qed.

  (** Adresse de l'élément [j - d] vue depuis [a + 8 j] (écriture du code : [wp + t * 8 - c]). *)
  Lemma pa_sub (a : word) (j d : nat) (c : Z) : (d <= j)%nat -> c = 8 * Z.of_nat d ->
    pa a (j - d) = ((a + bits.of_Z 32 (Z.of_nat j) * 8) - bits.of_Z 32 c)%Zmod.
  Proof.
    intros H Hc. unfold pa. apply Zmod.unsigned_inj.
    repeat (first [rewrite Zmod.unsigned_add | rewrite Zmod.unsigned_sub | rewrite Zmod.unsigned_mul | rewrite bits.unsigned_of_Z]).
    rewrite Nat2Z.inj_sub by lia. subst c.
    repeat (first [rewrite Z.add_mod_idemp_r by lia | rewrite Z.add_mod_idemp_l by lia | rewrite Zdiv.Zminus_mod_idemp_r by lia | rewrite Zdiv.Zminus_mod_idemp_l by lia | rewrite Z.mul_mod_idemp_l by lia | rewrite Z.mul_mod_idemp_r by lia]).
    rewrite (Z.mod_small 8 (2^32)) by lia.
    rewrite (Z.mod_eq (Z.of_nat j) (2^32)) by lia.
    match goal with |- _ = (?e) mod _ =>
      replace e with (Zmod.unsigned a + Z.of_nat j * 8 - 8 * Z.of_nat d + (-(8 * (Z.of_nat j / 2^32))) * 2^32) by ring end.
    rewrite Z.mod_add by lia. f_equal. ring.
  Qed.


  Lemma pa4_sub (a : word) (j d : nat) (c : Z) : (d <= j)%nat -> c = 8 * Z.of_nat d - 4 ->
    Zmod.add (pa a (j - d)) (bits.of_Z 32 4) = ((a + bits.of_Z 32 (Z.of_nat j) * 8) - bits.of_Z 32 c)%Zmod.
  Proof.
    intros H Hc. unfold pa. apply Zmod.unsigned_inj.
    repeat (first [rewrite Zmod.unsigned_add | rewrite Zmod.unsigned_sub | rewrite Zmod.unsigned_mul | rewrite bits.unsigned_of_Z]).
    rewrite Nat2Z.inj_sub by lia. subst c.
    repeat (first [rewrite Z.add_mod_idemp_r by lia | rewrite Z.add_mod_idemp_l by lia | rewrite Zdiv.Zminus_mod_idemp_r by lia | rewrite Zdiv.Zminus_mod_idemp_l by lia | rewrite Z.mul_mod_idemp_l by lia | rewrite Z.mul_mod_idemp_r by lia]).
    rewrite (Z.mod_small 8 (2^32)) by lia.
    rewrite (Z.mod_eq (Z.of_nat j) (2^32)) by lia.
    match goal with |- _ = (?e) mod _ =>
      replace e with (Zmod.unsigned a + Z.of_nat j * 8 - (8 * Z.of_nat d - 4) + (-(8 * (Z.of_nat j / 2^32))) * 2^32) by ring end.
    rewrite Z.mod_add by lia. f_equal. ring.
  Qed.

  Lemma parr8 (a : word) (s0 s1 s2 s3 s4 s5 s6 s7 : word * word) :
    Lift1Prop.iff1 (parr a [s0; s1; s2; s3; s4; s5; s6; s7])
      (sep (scalar32 a (fst s0)) (sep (scalar32 (Zmod.add a (bits.of_Z 32 4)) (snd s0))
      (sep (scalar32 (Zmod.add a (bits.of_Z 32 8)) (fst s1)) (sep (scalar32 (Zmod.add a (bits.of_Z 32 12)) (snd s1))
      (sep (scalar32 (Zmod.add a (bits.of_Z 32 16)) (fst s2)) (sep (scalar32 (Zmod.add a (bits.of_Z 32 20)) (snd s2))
      (sep (scalar32 (Zmod.add a (bits.of_Z 32 24)) (fst s3)) (sep (scalar32 (Zmod.add a (bits.of_Z 32 28)) (snd s3))
      (sep (scalar32 (Zmod.add a (bits.of_Z 32 32)) (fst s4)) (sep (scalar32 (Zmod.add a (bits.of_Z 32 36)) (snd s4))
      (sep (scalar32 (Zmod.add a (bits.of_Z 32 40)) (fst s5)) (sep (scalar32 (Zmod.add a (bits.of_Z 32 44)) (snd s5))
      (sep (scalar32 (Zmod.add a (bits.of_Z 32 48)) (fst s6)) (sep (scalar32 (Zmod.add a (bits.of_Z 32 52)) (snd s6))
      (sep (scalar32 (Zmod.add a (bits.of_Z 32 56)) (fst s7)) (scalar32 (Zmod.add a (bits.of_Z 32 60)) (snd s7))))))))))))))))).
  Proof.
    unfold parr, pairw. rewrite !array_cons, !array_nil.
    replace (Zmod.add a (bits.of_Z 32 8)) with (Zmod.add a (bits.of_Z 32 8)) by ring.
    replace (Zmod.add (Zmod.add a (bits.of_Z 32 8)) (bits.of_Z 32 8)) with (Zmod.add a (bits.of_Z 32 16)) by ring.
    replace (Zmod.add (Zmod.add (Zmod.add a (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) with (Zmod.add a (bits.of_Z 32 24)) by ring.
    replace (Zmod.add (Zmod.add (Zmod.add (Zmod.add a (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) with (Zmod.add a (bits.of_Z 32 32)) by ring.
    replace (Zmod.add (Zmod.add (Zmod.add (Zmod.add (Zmod.add a (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) with (Zmod.add a (bits.of_Z 32 40)) by ring.
    replace (Zmod.add (Zmod.add (Zmod.add (Zmod.add (Zmod.add (Zmod.add a (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) with (Zmod.add a (bits.of_Z 32 48)) by ring.
    replace (Zmod.add (Zmod.add (Zmod.add (Zmod.add (Zmod.add (Zmod.add (Zmod.add a (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) (bits.of_Z 32 8)) with (Zmod.add a (bits.of_Z 32 56)) by ring.
    cbn [fst snd]. rewrite !addr_add.
    repeat match goal with |- context [Zmod.of_Z ?m (?x + ?y)] => let z := eval vm_compute in (x + y) in change (Zmod.of_Z m (x + y)) with (Zmod.of_Z m z) end.
    cancel.
  Qed.
End Mem.
