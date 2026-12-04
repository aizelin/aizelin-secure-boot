(** Jalon 6a (ii) (4a) : de la machine à métriques ([MetricRiscvMachine], l'état de [compiler_correct_wp]) au modèle [RM] de [Boot0Isa.v].
    Route B : on garde [RM] ; la projection [getMachine] commute avec un pas ([Proj_run1] : le pas de [Run.run1 RV32IM] de
    [MetricMinimal] est celui de [Minimal] sur [getMachine], les métriques ne changent que dans [getMetrics]) ; puis un [runsTo]
    de la machine à métriques donne un [steps n] déterministe ([runsTo_steps], car le pas de [OState] est une fonction).
    Aucun axiome (hors [functional_extensionality_dep] hérité), aucun [Admitted]. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimal.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require riscv.Spec.Execute riscv.Spec.ExecuteI riscv.Spec.ExecuteI64 riscv.Spec.ExecuteM riscv.Spec.ExecuteM64 riscv.Spec.ExecuteCSR.
Require riscv.Spec.CSRSpec riscv.Spec.CSRGetSet.
Require compiler.FlatToRiscvCommon.
From AizelinSBProofs Require Boot0Safe.
From AizelinSBProofs Require Import Boot0Isa Boot0Mono Boot0MonoX Boot0Tail.
Import riscv.Platform.RiscvMachine.
#[local] Existing Instances Boot0Isa.mem32 Boot0Isa.mem32_ok Boot0Isa.regs32 Boot0Isa.regs32_ok Boot0Isa.RV32I_bitwidth.
Open Scope Z_scope.
#[local] Existing Instance riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage.
#[local] Existing Instance riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams.

Definition MRM : Type := @MetricRiscvMachine 32 _ regs32 mem32.

Definition Proj {A} (cM : OState MRM A) (c : OState RM A) : Prop :=
  forall m r m', cM m = (r, m') -> c (getMachine m) = (r, getMachine m').

Lemma Proj_Return {A} (a : A) : Proj (Return a) (Return a).
Proof. intros m r m' H. cbn in H |- *. inversion H; subst. reflexivity. Qed.

Lemma Proj_Bind {A B} (cM : OState MRM A) (c : OState RM A) (fM : A -> OState MRM B) (f : A -> OState RM B) :
  Proj cM c -> (forall a, Proj (fM a) (f a)) -> Proj (Bind cM fM) (Bind c f).
Proof.
  intros Hc Hf m r m' H. cbn in H |- *.
  destruct (cM m) as [ [a|] m1 ] eqn:E.
  - rewrite (Hc _ _ _ E). exact (Hf a _ _ _ H).
  - inversion H; subst. rewrite (Hc _ _ _ E). reflexivity.
Qed.

Lemma Proj_liftL0 {B} fl (f : OState RM B) : Proj (liftL0 fl f) f.
Proof.
  intros m r m' H. unfold liftL0 in H. destruct (f (getMachine m)) as [ob s'] eqn:E.
  inversion H; subst. cbn. first [reflexivity | exact E].
Qed.

(** Toute primitive de [MetricMinimal] est un [liftL] d'une primitive de [Minimal]. *)
Ltac pl := exact (Proj_liftL0 _ _).
Lemma Proj_translate a b c : Proj (@Spec.Machine.translate (OState MRM) (bits 32) _ _ _ _ a b c) (@Spec.Machine.translate (OState RM) (bits 32) _ _ _ _ a b c).
Proof. intros m r m' H. cbn in H |- *. inversion H; subst. reflexivity. Qed.
Lemma Proj_flushTLB : Proj (@Spec.Machine.flushTLB (OState MRM) (bits 32) _ _ _ _) (@Spec.Machine.flushTLB (OState RM) (bits 32) _ _ _ _).
Proof. intros m r m' H. cbn in H |- *. inversion H; subst. reflexivity. Qed.

Ltac proj :=
  match goal with
  | |- Proj (Bind _ _) _ => apply Proj_Bind; [ proj | let a := fresh "a" in intros a; proj ]
  | |- Proj (Return _) _ => apply Proj_Return
  | |- Proj (Spec.Machine.getRegister _) _ => pl
  | |- Proj (Spec.Machine.setRegister _ _) _ => pl
  | |- Proj Spec.Machine.getPC _ => pl
  | |- Proj (Spec.Machine.setPC _) _ => pl
  | |- Proj (Spec.Machine.loadByte _ _) _ => pl
  | |- Proj (Spec.Machine.loadHalf _ _) _ => pl
  | |- Proj (Spec.Machine.loadWord _ _) _ => pl
  | |- Proj (Spec.Machine.loadDouble _ _) _ => pl
  | |- Proj (Spec.Machine.storeByte _ _ _) _ => pl
  | |- Proj (Spec.Machine.storeHalf _ _ _) _ => pl
  | |- Proj (Spec.Machine.storeWord _ _ _) _ => pl
  | |- Proj (Spec.Machine.storeDouble _ _ _) _ => pl
  | |- Proj Spec.Machine.endCycleNormal _ => pl
  | |- Proj (Spec.Machine.endCycleEarly _) _ => pl
  | |- Proj (Spec.Machine.getCSRField _) _ => pl
  | |- Proj (Spec.Machine.setCSRField _ _) _ => pl
  | |- Proj Spec.Machine.getPrivMode _ => pl
  | |- Proj (Spec.Machine.setPrivMode _) _ => pl
  | |- Proj (Spec.Machine.fence _ _) _ => pl
  | |- Proj (Spec.Machine.translate _ _ _) _ => apply Proj_translate
  | |- Proj Spec.Machine.flushTLB _ => apply Proj_flushTLB
  | |- Proj Spec.Machine.getCSR_Time _ => cbv [Spec.Machine.getCSR_Time Spec.Machine.DefaultRiscvState]; gunf; proj
  | |- Proj Spec.Machine.getCSR_Cycle _ => cbv [Spec.Machine.getCSR_Cycle Spec.Machine.DefaultRiscvState]; gunf; proj
  | |- Proj Spec.Machine.getCSR_InstRet _ => cbv [Spec.Machine.getCSR_InstRet Spec.Machine.DefaultRiscvState]; gunf; proj
  | |- Proj (Spec.Machine.makeReservation _) _ => pl
  | |- Proj (Spec.Machine.clearReservation _) _ => pl
  | |- Proj (Spec.Machine.checkReservation _) _ => pl
  | |- Proj (leakEvent _) _ => pl
  | |- Proj (match ?x with _ => _ end) _ => destruct x; proj
  | |- ?g => idtac "STUCK" g; fail
  end.

Definition run1M : OState MRM unit := (Run.run1 (width := 32) RV32IM : OState MRM unit).
Lemma Proj_run1 : Proj run1M (Run.run1 RV32IM : OState RM unit).
Proof.
  unfold run1M, Run.run1.
  apply Proj_Bind; [pl | intros pc].
  apply Proj_Bind; [pl | intros u1].
  apply Proj_Bind; [pl | intros inst]. cbv zeta.
  apply Proj_Bind; [ gunf; proj | intros le ].
  apply Proj_Bind; [pl | intros u2].
  apply Proj_Bind; [ gunf; proj | intros u3 ].
  pl.
Qed.
Print Assumptions Proj_run1.

(** Un pas de la machine à métriques ; sa projection est un pas de [RM]. *)
Definition stepM (m : MRM) : option MRM :=
  match run1M m with (Some _, m') => Some m' | (None, _) => None end.

Lemma stepM_stepf m m' : stepM m = Some m' -> stepf (getMachine m) = Some (getMachine m').
Proof.
  unfold stepM. destruct (run1M m) as [ [u|] m1 ] eqn:E; intros H; [|discriminate].
  inversion H; subst. unfold stepf. rewrite (Proj_run1 _ _ _ E). reflexivity.
Qed.

Notation stepsM := (Boot0Safe.steps MRM stepM).

Lemma stepsM_stepsRM n : forall m m', stepsM n m = Some m' -> stepsRM n (getMachine m) = Some (getMachine m').
Proof.
  induction n as [|n IH]; intros m m' H; cbn in H.
  - inversion H; subst. reflexivity.
  - destruct (stepM m) as [m1|] eqn:E; [|discriminate].
    cbn. rewrite (stepM_stepf _ _ E). exact (IH _ _ H).
Qed.

(** [runsTo] de [compiler_correct_wp] -> exécution déterministe : le pas de [OState] est une fonction, donc « il existe un état
    où [P] tient » devient « après [n] pas, l'état [m'] vérifie [P] ». *)
Lemma runsTo_steps (P : MRM -> Prop) (m : MRM) :
  FlatToRiscvCommon.runsTo (iset := RV32IM) (width := 32) (M := OState MRM) m P ->
  exists n m', stepsM n m = Some m' /\ P m'.
Proof.
  unfold FlatToRiscvCommon.runsTo. intros H.
  induction H as [m0 P0 HP | m0 P0 midset Hstep Hrest IH].
  - exists 0%nat, m0. split; [reflexivity | exact HP].
  - cbn in Hstep. destruct Hstep as (a & s' & E & Hmid).
    destruct (IH s' Hmid) as (n & m' & Hn & HP).
    exists (S n), m'. split; [|exact HP].
    assert (E' : run1M m0 = (Some a, s')) by exact E.
    cbn. unfold stepM. rewrite E'. exact Hn.
Qed.
Print Assumptions runsTo_steps.
Print Assumptions stepsM_stepsRM.

(** Combiné avec [Boot0Tail] : une exécution de [n] pas de la machine à métriques dont l'état final projette sur un état de retour
    vérifiant [Inv] donne [TailContract]. *)
Lemma tail_contract_metric (Verified : Prop) (s_call s_ent : MRM) (s_ret : MRM) n :
  stepM s_call = Some s_ent -> stepsM n s_ent = Some s_ret ->
  pcZ (getMachine s_ret) = addr_of 61 -> Inv (getMachine s_ret) -> (a0Z (getMachine s_ret) = 1 -> Verified) ->
  Boot0Safe.TailContract RM stepf pcZ a0Z Inv (addr_of 61) Verified (getMachine s_ent).
Proof.
  intros Hc Hn Hpc HI Hv.
  exact (tail_contract Verified (getMachine s_call) (getMachine s_ent) (getMachine s_ret) n
           (stepM_stepf _ _ Hc) (stepsM_stepsRM _ _ _ Hn) Hpc HI Hv).
Qed.
Print Assumptions tail_contract_metric.
