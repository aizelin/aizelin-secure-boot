(** Correction des pas de boucle de [Sha512Code] qui touchent la mémoire. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array bedrock2.ZnWords.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String.
Import ListNotations.
From AizelinSB Require Import Sha512 Sha512Bits Sha512Spec Sha512Code Sha512Mem Sha512Prims Sha512Block.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Lemma list4 {A} (l : list A) : List.length l = 4%nat -> exists a b c d, l = [a; b; c; d].
Proof. destruct l as [|a [|b [|c [|d [|e l]]]]]; simpl; intros; try discriminate; eauto. Qed.

Lemma firstn_add' {A} n m (l : list A) : firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof.
  revert l; induction n; intros l; [simpl; reflexivity|].
  destruct l as [|x l]; simpl; [destruct m; reflexivity|]. f_equal. apply IHn.
Qed.
Lemma win8 (blk : list Init.Byte.byte) (j : nat) b0 b1 b2 b3 b4 b5 b6 b7 :
  firstn 4 (skipn (8 * j) blk) = [b0; b1; b2; b3] -> firstn 4 (skipn (8 * j + 4) blk) = [b4; b5; b6; b7] ->
  take 8 (drop (8 * j) (map byte.unsigned blk)) = map byte.unsigned [b0; b1; b2; b3; b4; b5; b6; b7].
Proof.
  intros E1 E2. rewrite take_firstn, drop_skipn, skipn_map, firstn_map.
  assert (E8: firstn 8 (skipn (8 * j) blk) = firstn (4 + 4) (skipn (8 * j) blk)) by reflexivity.
  rewrite E8, firstn_add', skipn_skipn, E1.
  replace (4 + 8 * j)%nat with (8 * j + 4)%nat by lia. rewrite E2. reflexivity.
Qed.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Global Instance spec_of_blk_step : spec_of "blk_step" :=
    fnspec! "blk_step" wp bp t / (blk : list Init.Byte.byte) (ws : list (word * word)) (j : nat) R,
    { requires k tr m := m =* array ptsto (bits.of_Z 32 1) bp blk * parr wp ws * R /\
        List.length blk = 128%nat /\ List.length ws = 80%nat /\ t = bits.of_Z 32 (Z.of_nat j) /\ (j < 16)%nat;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists h l, M =* array ptsto (bits.of_Z 32 1) bp blk * parr wp (setnth j (h, l) ws) * R /\
          pr h l = be_word (take 8 (drop (8 * j) (map byte.unsigned blk))) }.

  Lemma blk_step_ok : program_logic_goal_for_function! blk_step.
  Proof.
    repeat straightline.
    pose proof (bytes_chunk2 bp blk (8 * j) ltac:(lia)) as Hc.
    seprewrite_in Hc H0.
    destruct (list4 (firstn 4 (skipn (8 * j) blk)) ltac:(rewrite length_firstn, length_skipn; lia)) as (b0 & b1 & b2 & b3 & E1).
    destruct (list4 (firstn 4 (skipn (8 * j + 4) blk)) ltac:(rewrite length_firstn, length_skipn; lia)) as (b4 & b5 & b6 & b7 & E2).
    rewrite E1, E2 in H0.
    assert (EA: (bp + t * 8)%Zmod = Zmod.add bp (bits.of_Z 32 (Z.of_nat (8 * j)))).
    { subst t. rewrite Nat2Z.inj_mul. ZnWords. }
    assert (EB: (bp + t * 8 + 4)%Zmod = Zmod.add bp (bits.of_Z 32 (Z.of_nat (8 * j) + 4))).
    { subst t. rewrite Nat2Z.inj_mul. ZnWords. }
    rewrite <-EA in H0. rewrite <-EB in H0.
    repeat straightline.
    straightline_call.
    { ecancel_assumption. }
    intros (v1 & -> & -> & -> & (kk1 & Hk1) & Hv1).
    repeat straightline.
    straightline_call.
    { ecancel_assumption. }
    intros (v2 & -> & -> & -> & (kk2 & Hk2) & Hv2).
    repeat straightline.
    pose proof (parr_get wp ws j (bits.of_Z 32 0, bits.of_Z 32 0) ltac:(lia)) as Hg.
    seprewrite_in Hg H0.
    unfold pairw in H0. cbn [fst snd] in H0.
    assert (ED: pa wp j = (wp + t * 8)%Zmod) by (subst t; unfold pa; ZnWords).
    assert (EF: Zmod.add (pa wp j) (bits.of_Z 32 4) = (wp + t * 8 + 4)%Zmod) by (rewrite ED; ring).
    rewrite EF, ED in H0.
    eapply store_four_of_sep; [ecancel_assumption|].
    intros m2 Hm2.
    repeat straightline.
    repeat straightline.
    split.
    { subst a0 a. close_trace. }
    exists v1, v2. split.
    - coqutil.Map.SeparationLogic.seprewrite Hc. rewrite E1, E2. rewrite <-EA, <-EB.
      coqutil.Map.SeparationLogic.seprewrite (parr_set wp ws j (v1, v2) ltac:(lia)).
      unfold pairw. cbn [fst snd]. rewrite EF, ED.
      ecancel_assumption.
    - unfold pr. rewrite Hv1, Hv2.
      rewrite (win8 blk j b0 b1 b2 b3 b4 b5 b6 b7 E1 E2).
      cbn [map be_word Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ]. ring.
  Qed.
End WithParameters.
