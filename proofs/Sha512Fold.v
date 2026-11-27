(** Copie et repliement de l'état de travail dans l'état de hachage. *)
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
From AizelinSB Require Import Sha512 Sha512Bits Sha512Spec Sha512Code Sha512Mem Sha512Prims Sha512Block Sha512Steps Sha512Sched Sha512Round.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Definition dz : word * word := (bits.of_Z 32 0, bits.of_Z 32 0).

  Global Instance spec_of_copy_step : spec_of "copy_step" :=
    fnspec! "copy_step" sp hp i / (ss hs : list (word * word)) (j : nat) R,
    { requires k tr m := m =* parr sp ss * parr hp hs * R /\
        List.length ss = 8%nat /\ List.length hs = 8%nat /\ i = bits.of_Z 32 (Z.of_nat j) /\ (j < 8)%nat;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        M =* parr sp (setnth j (nth j hs dz) ss) * parr hp hs * R }.

  Lemma copy_step_ok : program_logic_goal_for_function! copy_step.
  Proof.
    repeat straightline.
    eassert (Hh: (parr hp hs * _)%sep m) by ecancel_assumption.
    pose proof (parr_scalars m hp hs _ j dz Hh ltac:(lia)) as XH. clear Hh.
    assert (EH: pa hp j = (hp + i * 8)%Zmod) by (subst i; unfold pa; ZnWords).
    assert (E4: forall q, Zmod.add (pa q j) (bits.of_Z 32 4) = (q + i * 8 + 4)%Zmod) by (intros q; subst i; unfold pa; ZnWords).
    rewrite (E4 hp), EH in XH.
    match goal with Hm : (parr sp ss ⋆ _)%sep m |- _ =>
      pose proof (parr_get sp ss j dz ltac:(lia)) as Hg; seprewrite_in Hg Hm end.
    unfold pairw in *. cbn [fst snd] in *.
    assert (ES: pa sp j = (sp + i * 8)%Zmod) by (subst i; unfold pa; ZnWords).
    assert (ES4: Zmod.add (pa sp j) (bits.of_Z 32 4) = (sp + i * 8 + 4)%Zmod) by (rewrite ES; ring).
    match goal with Hm : context [scalar32 (pa sp j)] |- _ => rewrite ES4, ES in Hm end.
    repeat straightline.
    split.
    { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
    coqutil.Map.SeparationLogic.seprewrite (parr_set sp ss j (nth j hs dz) ltac:(lia)).
    unfold pairw. cbn [fst snd]. rewrite ES4, ES.
    ecancel_assumption.
  Qed.

  Global Instance spec_of_fold_step : spec_of "fold_step" :=
    fnspec! "fold_step" hp sp i / (hs ss : list (word * word)) (j : nat) R,
    { requires k tr m := m =* parr hp hs * parr sp ss * R /\
        List.length hs = 8%nat /\ List.length ss = 8%nat /\ i = bits.of_Z 32 (Z.of_nat j) /\ (j < 8)%nat;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists h l, M =* parr hp (setnth j (h, l) hs) * parr sp ss * R /\
          pr h l = addw (nth j (vals hs) 0) (nth j (vals ss) 0) }.

  Lemma fold_step_ok : program_logic_goal_for_function! fold_step.
  Proof.
    repeat straightline.
    eassert (Hs: (parr sp ss * _)%sep m) by ecancel_assumption.
    pose proof (parr_scalars m sp ss _ j dz Hs ltac:(lia)) as XS. clear Hs.
    assert (EP: pa sp j = (sp + i * 8)%Zmod) by (subst i; unfold pa; ZnWords).
    assert (E4: forall q, Zmod.add (pa q j) (bits.of_Z 32 4) = (q + i * 8 + 4)%Zmod) by (intros q; subst i; unfold pa; ZnWords).
    rewrite (E4 sp), EP in XS.
    match goal with Hm : (parr hp hs ⋆ _)%sep m |- _ =>
      pose proof (parr_get hp hs j dz ltac:(lia)) as Hg; seprewrite_in Hg Hm end.
    unfold pairw in *. cbn [fst snd] in *.
    assert (EH: pa hp j = (hp + i * 8)%Zmod) by (subst i; unfold pa; ZnWords).
    assert (EH4: Zmod.add (pa hp j) (bits.of_Z 32 4) = (hp + i * 8 + 4)%Zmod) by (rewrite EH; ring).
    match goal with Hm : context [scalar32 (pa hp j)] |- _ => rewrite EH4, EH in Hm end.
    repeat straightline.
    straightline_call. { exact I. }
    intros (rh & rl & -> & -> & -> & (kk & Hk) & Hr). repeat straightline.
    split.
    { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
    exists rh, rl. split.
    - coqutil.Map.SeparationLogic.seprewrite (parr_set hp hs j (rh, rl) ltac:(lia)).
      unfold pairw. cbn [fst snd]. rewrite EH4, EH.
      ecancel_assumption.
    - rewrite Hr. rewrite !vals_nth by lia. reflexivity.
  Qed.
End WithParameters.
