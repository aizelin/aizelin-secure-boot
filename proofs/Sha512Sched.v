(** Pas de l'échéancier : W[t] pour t >= 16. *)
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
From AizelinSB Require Import Sha512 Sha512Bits Sha512Spec Sha512Code Sha512Mem Sha512Prims Sha512Block Sha512Steps.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Definition vals (ps : list (word * word)) : list Z := List.map (fun p => pr (fst p) (snd p)) ps.

  Lemma vals_nth (ws : list (word * word)) i : (i < List.length ws)%nat ->
    nth i (vals ws) 0 = pr (fst (nth i ws (bits.of_Z 32 0, bits.of_Z 32 0))) (snd (nth i ws (bits.of_Z 32 0, bits.of_Z 32 0))).
  Proof.
    intros H. unfold vals.
    replace 0 with ((fun p : word * word => pr (fst p) (snd p)) (bits.of_Z 32 0, bits.of_Z 32 0)) at 1 by reflexivity.
    first [exact (map_nth (fun p : word * word => pr (fst p) (snd p)) ws (bits.of_Z 32 0, bits.of_Z 32 0) i) | exact (eq_sym (map_nth (fun p : word * word => pr (fst p) (snd p)) ws (bits.of_Z 32 0, bits.of_Z 32 0) i))].
  Qed.

  Global Instance spec_of_sched_step : spec_of "sched_step" :=
    fnspec! "sched_step" wp t / (ws : list (word * word)) (j : nat) R,
    { requires k tr m := m =* parr wp ws * R /\ List.length ws = 80%nat /\
        t = bits.of_Z 32 (Z.of_nat j) /\ (16 <= j < 80)%nat;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists h l, M =* parr wp (setnth j (h, l) ws) * R /\ pr h l = wnext (vals ws) j }.

  Lemma sched_step_ok : program_logic_goal_for_function! sched_step.
  Proof.
    repeat straightline.
    pose (dz := (bits.of_Z 32 0, bits.of_Z 32 0) : word * word).
    pose proof (parr_scalars m wp ws R (j - 2) dz H4 ltac:(lia)) as X1.
    pose proof (parr_scalars m wp ws R (j - 7) dz H4 ltac:(lia)) as X2.
    pose proof (parr_scalars m wp ws R (j - 15) dz H4 ltac:(lia)) as X3.
    pose proof (parr_scalars m wp ws R (j - 16) dz H4 ltac:(lia)) as X4.
    rewrite (pa4_sub wp j 2 12 ltac:(lia) eq_refl), (pa_sub wp j 2 16 ltac:(lia) eq_refl) in X1.
    rewrite (pa4_sub wp j 7 52 ltac:(lia) eq_refl), (pa_sub wp j 7 56 ltac:(lia) eq_refl) in X2.
    rewrite (pa4_sub wp j 15 116 ltac:(lia) eq_refl), (pa_sub wp j 15 120 ltac:(lia) eq_refl) in X3.
    rewrite (pa4_sub wp j 16 124 ltac:(lia) eq_refl), (pa_sub wp j 16 128 ltac:(lia) eq_refl) in X4.
    repeat straightline.
    straightline_call. { exact I. }
    intros (r1h & r1l & -> & -> & -> & (kk1 & Hk1) & Hr1).
    repeat straightline.
    straightline_call. { exact I. }
    intros (r2h & r2l & -> & -> & -> & (kk2 & Hk2) & Hr2).
    repeat straightline.
    straightline_call. { exact I. }
    intros (r3h & r3l & -> & -> & -> & (kk3 & Hk3) & Hr3).
    repeat straightline.
    straightline_call. { exact I. }
    intros (r4h & r4l & -> & -> & -> & (kk4 & Hk4) & Hr4).
    repeat straightline.
    straightline_call. { exact I. }
    intros (r5h & r5l & -> & -> & -> & (kk5 & Hk5) & Hr5).
    repeat straightline.
    clear X1 X2 X3 X4.
    pose proof (parr_get wp ws j dz ltac:(lia)) as Hg.
    seprewrite_in Hg H4.
    unfold pairw in H4. cbn [fst snd] in H4.
    assert (ED: pa wp j = (wp + t * 8)%Zmod) by (subst t; unfold pa; ZnWords).
    assert (EF: Zmod.add (pa wp j) (bits.of_Z 32 4) = (wp + t * 8 + 4)%Zmod) by (rewrite ED; ring).
    rewrite EF, ED in H4.
    eapply store_four_of_sep; [ecancel_assumption|].
    intros m2 Hm2.
    repeat straightline.
    split.
    { subst a3 a2 a1 a0 a. close_trace. }
    exists r5h, r5l. split.
    - coqutil.Map.SeparationLogic.seprewrite (parr_set wp ws j (r5h, r5l) ltac:(lia)).
      unfold pairw. cbn [fst snd]. rewrite EF, ED.
      ecancel_assumption.
    - rewrite Hr5, Hr3, Hr4, Hr1, Hr2. unfold wnext. rewrite !vals_nth by lia. reflexivity.
  Qed.
End WithParameters.
