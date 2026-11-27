(** Correction des fonctions bedrock2 sans mémoire de [Sha512Code] : somme 64 bits, Σ0, Σ1, σ0, σ1. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String.
Import ListNotations.
From AizelinSB Require Import Sha512 Sha512Bits Sha512Code.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

(** Fermeture de l'existence de la trace : [K = k' ++ k] où [K] est une liste d'événements de fuite. *)
Ltac pfx X k :=
  lazymatch X with
  | k => constr:(@nil leakage_event)
  | ?l ++ k => l
  | ?a :: ?r => let p := pfx r k in constr:(a :: p)
  | ?l ++ ?r => let p := pfx r k in constr:(l ++ p)
  end.
Ltac close_trace :=
  eexists; lazymatch goal with
  | |- ?X = ?kp ++ ?k => let p := pfx X k in unify kp p; repeat (first [rewrite <-List.app_assoc | progress cbn [app]]); reflexivity
  end.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Global Instance spec_of_add64 : spec_of "add64" :=
    fnspec! "add64" ah al bh bl ~> rh rl,
    { requires k t m := True;
      ensures K T M := T = t /\ M = m /\ (exists k', K = k' ++ k) /\
        pr rh rl = addw (pr ah al) (pr bh bl) }.

  Lemma add64_ok : program_logic_goal_for_function! add64.
  Proof.
    repeat straightline. split; [close_trace|].
    exact (add_pr ah al bh bl).
  Qed.

  Global Instance spec_of_bsig0 : spec_of "bsig0" :=
    fnspec! "bsig0" h l ~> rh rl,
    { requires k t m := True;
      ensures K T M := T = t /\ M = m /\ (exists k', K = k' ++ k) /\
        pr rh rl = Sigma0 (pr h l) }.

  Lemma bsig0_ok : program_logic_goal_for_function! bsig0.
  Proof.
    repeat straightline. split; [close_trace|].
    unfold Sigma0.
    change 34 with (32 + 2). change 39 with (32 + 7).
    rewrite (rotr_lt h l 28 ltac:(lia)), (rotr_ge h l 2 ltac:(lia)), (rotr_ge h l 7 ltac:(lia)).
    rewrite !pr_xor. reflexivity.
  Qed.

  Global Instance spec_of_bsig1 : spec_of "bsig1" :=
    fnspec! "bsig1" h l ~> rh rl,
    { requires k t m := True;
      ensures K T M := T = t /\ M = m /\ (exists k', K = k' ++ k) /\
        pr rh rl = Sigma1 (pr h l) }.

  Lemma bsig1_ok : program_logic_goal_for_function! bsig1.
  Proof.
    repeat straightline. split; [close_trace|].
    unfold Sigma1.
    change 41 with (32 + 9).
    rewrite (rotr_lt h l 14 ltac:(lia)), (rotr_lt h l 18 ltac:(lia)), (rotr_ge h l 9 ltac:(lia)).
    rewrite !pr_xor. reflexivity.
  Qed.

  Global Instance spec_of_ssig0 : spec_of "ssig0" :=
    fnspec! "ssig0" h l ~> rh rl,
    { requires k t m := True;
      ensures K T M := T = t /\ M = m /\ (exists k', K = k' ++ k) /\
        pr rh rl = sigma0 (pr h l) }.

  Lemma ssig0_ok : program_logic_goal_for_function! ssig0.
  Proof.
    repeat straightline. split; [close_trace|].
    unfold sigma0.
    rewrite (rotr_lt h l 1 ltac:(lia)), (rotr_lt h l 8 ltac:(lia)), (shr_lt h l 7 ltac:(lia)).
    rewrite !pr_xor. reflexivity.
  Qed.

  Global Instance spec_of_ssig1 : spec_of "ssig1" :=
    fnspec! "ssig1" h l ~> rh rl,
    { requires k t m := True;
      ensures K T M := T = t /\ M = m /\ (exists k', K = k' ++ k) /\
        pr rh rl = sigma1 (pr h l) }.

  Lemma ssig1_ok : program_logic_goal_for_function! ssig1.
  Proof.
    repeat straightline. split; [close_trace|].
    unfold sigma1.
    change 61 with (32 + 29).
    rewrite (rotr_lt h l 19 ltac:(lia)), (rotr_ge h l 29 ltac:(lia)), (shr_lt h l 6 ltac:(lia)).
    rewrite !pr_xor. reflexivity.
  Qed.
End WithParameters.
