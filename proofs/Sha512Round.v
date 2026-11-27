(** Une ronde de SHA-512 (§6.4.2). *)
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
From AizelinSB Require Import Sha512 Sha512Bits Sha512Spec Sha512Code Sha512Mem Sha512Prims Sha512Block Sha512Steps Sha512Sched.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Lemma list8 {A} (l : list A) : List.length l = 8%nat -> exists a b c d e f g h, l = [a; b; c; d; e; f; g; h].
Proof. destruct l as [|a [|b [|c [|d [|e [|f [|g [|h [|i l]]]]]]]]]; simpl; intros; try discriminate; eauto 20. Qed.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Global Instance spec_of_round_step : spec_of "round_step" :=
    fnspec! "round_step" sp wp kp t / (st ws ks : list (word * word)) (j : nat) R,
    { requires k tr m := m =* parr sp st * parr wp ws * parr kp ks * R /\
        List.length st = 8%nat /\ List.length ws = 80%nat /\ List.length ks = 80%nat /\
        t = bits.of_Z 32 (Z.of_nat j) /\ (j < 80)%nat;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists st', M =* parr sp st' * parr wp ws * parr kp ks * R /\ List.length st' = 8%nat /\
          vals st' = to_list (round (of_list (vals st)) (nth j (vals ks) 0) (nth j (vals ws) 0)) }.

  Lemma round_step_ok : program_logic_goal_for_function! round_step.
  Proof.
    repeat straightline.
    destruct (list8 st ltac:(match goal with Hl : Datatypes.length st = 8%nat |- _ => exact Hl end)) as (s0 & s1 & s2 & s3 & s4 & s5 & s6 & s7 & ->).
    pose (dz := (bits.of_Z 32 0, bits.of_Z 32 0) : word * word).
    eassert (Hk: (parr kp ks * _)%sep m) by ecancel_assumption.
    eassert (Hw: (parr wp ws * _)%sep m) by ecancel_assumption.
    pose proof (parr_scalars m kp ks _ j dz Hk ltac:(lia)) as XK.
    pose proof (parr_scalars m wp ws _ j dz Hw ltac:(lia)) as XW.
    clear Hk Hw.
    match goal with Hm : (parr sp _ ⋆ _)%sep m |- _ => seprewrite_in (parr8 sp s0 s1 s2 s3 s4 s5 s6 s7) Hm end.
    assert (EK: pa kp j = (kp + t * 8)%Zmod) by (subst t; unfold pa; ZnWords).
    assert (EW: pa wp j = (wp + t * 8)%Zmod) by (subst t; unfold pa; ZnWords).
    assert (E4: forall a, Zmod.add (pa a j) (bits.of_Z 32 4) = (a + t * 8 + 4)%Zmod) by (intros a; subst t; unfold pa; ZnWords).
    rewrite (E4 kp), EK in XK. rewrite (E4 wp), EW in XW.
    repeat straightline.
    straightline_call. { exact I. }
    intros (c1h & c1l & -> & -> & -> & (kk1 & Hk1) & Hr1). repeat straightline.
    straightline_call. { exact I. }
    intros (c2h & c2l & -> & -> & -> & (kk2 & Hk2) & Hr2). repeat straightline.
    straightline_call. { exact I. }
    intros (c3h & c3l & -> & -> & -> & (kk3 & Hk3) & Hr3). repeat straightline.
    straightline_call. { exact I. }
    intros (c4h & c4l & -> & -> & -> & (kk4 & Hk4) & Hr4). repeat straightline.
    straightline_call. { exact I. }
    intros (c5h & c5l & -> & -> & -> & (kk5 & Hk5) & Hr5). repeat straightline.
    straightline_call. { exact I. }
    intros (c6h & c6l & -> & -> & -> & (kk6 & Hk6) & Hr6). repeat straightline.
    straightline_call. { exact I. }
    intros (c7h & c7l & -> & -> & -> & (kk7 & Hk7) & Hr7). repeat straightline.
    straightline_call. { exact I. }
    intros (c8h & c8l & -> & -> & -> & (kk8 & Hk8) & Hr8). repeat straightline.
    straightline_call. { exact I. }
    intros (c9h & c9l & -> & -> & -> & (kk9 & Hk9) & Hr9). repeat straightline.
    split.
    { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
    exists [(c8h, c8l); s0; s1; s2; (c9h, c9l); s4; s5; s6]. split; [|split].
    - coqutil.Map.SeparationLogic.seprewrite (parr8 sp (c8h, c8l) s0 s1 s2 (c9h, c9l) s4 s5 s6).
      cbn [fst snd]. ecancel_assumption.
    - reflexivity.
    - assert (HCh : pr chh chl = Ch (pr (fst s4) (snd s4)) (pr (fst s5) (snd s5)) (pr (fst s6) (snd s6))) by (symmetry; exact (Ch_pr _ _ _ _ _ _)).
      assert (HMaj : pr majh majl = Maj (pr (fst s0) (snd s0)) (pr (fst s1) (snd s1)) (pr (fst s2) (snd s2))) by (symmetry; exact (Maj_pr _ _ _ _ _ _)).
      cbn [vals List.map fst snd of_list round to_list].
      rewrite !vals_nth by lia.
      rewrite Hr9, Hr8, Hr7, Hr6, Hr5, Hr4, Hr3, Hr2, Hr1, HCh, HMaj.
      reflexivity.
  Qed.
End WithParameters.
