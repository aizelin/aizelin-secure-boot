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
End Mem.
