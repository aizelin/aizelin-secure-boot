(** Jalon 6a : instance [MetricPrimitives MetricMinimalMetricPrimitivesParams] démontrée localement (en remplacement de
    [MetricMinimal.MetricMinimalSatisfiesMetricPrimitives], [Admitted] "TODO!" dans riscv-coq). *)
From Stdlib Require Import ZArith List.
Import ListNotations.
Require Import coqutil.Map.Interface coqutil.Z.Lia.
Require Import riscv.Utility.Monads. Import OStateOperations.
Require Import riscv.Spec.Decode riscv.Platform.Memory riscv.Spec.Machine riscv.Spec.Execute riscv.Utility.Utility.
Require Import riscv.Spec.Primitives riscv.Platform.RiscvMachine riscv.Platform.Minimal riscv.Platform.MetricRiscvMachine
  riscv.Platform.MetricLogging riscv.Spec.MetricPrimitives riscv.Platform.MetricMinimal.
Open Scope Z_scope. Open Scope bool_scope.

Section PR.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte}.
  Context {Registers: map.map Register word}.
  Instance Boot0PR_mcomp_sat_spec: mcomp_sat_spec MetricMinimalMetricPrimitivesParams.
  Proof.
    constructor.
    - intros A B s post m f. simpl. unfold computation_with_answer_satisfies. split.
      + intros (mid & (a & s1 & E & Hm) & Hf). destruct (Hf a s1 Hm) as (b & s2 & E2 & P).
        exists b, s2. split; [|exact P]. simpl. rewrite E. exact E2.
      + intros (b & s2 & E & P). simpl in E. destruct (m s) as [[a|] s1] eqn:Em; [|discriminate].
        exists (fun a' s' => a' = a /\ s' = s1). split.
        * exists a, s1. auto.
        * intros a' s' (-> & ->). exists b, s2. auto.
    - intros A s post a. simpl. unfold computation_with_answer_satisfies. split.
      + intros P. exists a, s. split; [reflexivity|exact P].
      + intros (a' & s' & E & P). simpl in E. inversion E; subst. exact P.
  Qed.

  Lemma lift_sat{B: Type} fl (f: OState RiscvMachine B) (initialL: MetricRiscvMachine)
        (post: B -> MetricRiscvMachine -> Prop):
    computation_with_answer_satisfies f initialL.(getMachine)
      (fun b m => post b (mkMetricRiscvMachine m (fl initialL.(getMetrics)))) ->
    computation_with_answer_satisfies (liftL0 fl f) initialL post.
  Proof.
    destruct initialL as [m mc]. simpl. intros (a & s' & E & P).
    exists a, (mkMetricRiscvMachine s' (fl mc)). split; [|exact P].
    unfold liftL0. simpl. rewrite E. reflexivity.
  Qed.

  Lemma lift_sane{B: Type} fl (f: OState RiscvMachine B):
    Primitives.mcomp_sane (p := MinimalPrimitivesParams) f ->
    mcomp_sane (p := MetricMinimalMetricPrimitivesParams) (liftL0 fl f).
  Proof.
    unfold Primitives.mcomp_sane, mcomp_sane. intros S st post _ H.
    destruct st as [m mc]. simpl in *.
    destruct H as (a & s' & E & P). unfold liftL0 in E. simpl in E.
    destruct (f m) as [o s0] eqn:Ef. inversion E. subst o s'. clear E.
    specialize (S m (fun a0 s1 => a0 = a /\ s1 = s0) I).
    assert (Hs: computation_with_answer_satisfies f m (fun a0 s1 => a0 = a /\ s1 = s0)).
    { exists a, s0. auto. }
    specialize (S Hs). destruct S as [_ (a1 & s1 & E1 & ((Ha & Hs1) & (diff & Hd)) & _)].
    rewrite Ef in E1. inversion E1. subst a1 s1. clear E1.
    split.
    - exists a, (mkMetricRiscvMachine s0 (fl mc)). auto.
    - exists a, (mkMetricRiscvMachine s0 (fl mc)). split.
      + unfold liftL0. simpl. rewrite Ef. reflexivity.
      + split; [split; [exact P|]|exact I].
        simpl. exists diff. exact Hd.
  Qed.

  Instance Boot0PR_Sane: @MetricPrimitivesSane width BW Registers Mem (OState (@MetricRiscvMachine width BW Registers Mem)) (OState_Monad _) IsMetricRiscvMachineWithLeakage (@MetricMinimalMetricPrimitivesParams width BW Mem Registers).
  Proof.
    constructor.
    - intros. apply lift_sane. refine (@Primitives.getRegister_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.setRegister_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _).
    - intros. apply lift_sane. refine (@Primitives.loadByte_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _).
    - intros. apply lift_sane. refine (@Primitives.loadHalf_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _).
    - intros. apply lift_sane. refine (@Primitives.loadWord_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _).
    - intros. apply lift_sane. refine (@Primitives.loadDouble_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _).
    - intros. apply lift_sane. refine (@Primitives.storeByte_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _ _).
    - intros. apply lift_sane. refine (@Primitives.storeHalf_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _ _).
    - intros. apply lift_sane. refine (@Primitives.storeWord_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _ _).
    - intros. apply lift_sane. refine (@Primitives.storeDouble_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _ _).
    - intros. apply lift_sane. refine (@Primitives.makeReservation_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.clearReservation_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.checkReservation_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.getCSRField_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.setCSRField_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _).
    - intros. apply lift_sane. refine (@Primitives.getPrivMode_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane).
    - intros. apply lift_sane. refine (@Primitives.setPrivMode_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.fence_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _ _).
    - intros. apply lift_sane. refine (@Primitives.leakEvent_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.getPC_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane).
    - intros. apply lift_sane. refine (@Primitives.setPC_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
    - intros. apply lift_sane. refine (@Primitives.endCycleNormal_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane).
    - intros. apply lift_sane. refine (@Primitives.endCycleEarly_sane _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSane _).
  Qed.

  Instance Boot0PR_Prims: @MetricPrimitives width BW Registers Mem (OState (@MetricRiscvMachine width BW Registers Mem)) (OState_Monad _) IsMetricRiscvMachineWithLeakage (@MetricMinimalMetricPrimitivesParams width BW Mem Registers).
  Proof.
    constructor.
    1: exact Boot0PR_mcomp_sat_spec.
    1: exact Boot0PR_Sane.
    - 
      intros [m mc] x post H; apply (lift_sat id);
      exact (@Primitives.spec_getRegister _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m x (fun u m' => post u (mkMetricRiscvMachine m' mc)) H).
    - 
      intros [m mc] x v post H; apply (lift_sat id);
      exact (@Primitives.spec_setRegister _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m x v (fun u m' => post u (mkMetricRiscvMachine m' mc)) H).
    - unfold spec_load.
      intros [m mc] addr kind post H; apply (lift_sat (addMetricLoads 1));
      exact (@Primitives.spec_loadByte _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricLoads 1) mc))) H).
    - unfold spec_load.
      intros [m mc] addr kind post H; apply (lift_sat (addMetricLoads 1));
      exact (@Primitives.spec_loadHalf _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricLoads 1) mc))) H).
    - unfold spec_load.
      intros [m mc] addr kind post H; apply (lift_sat (addMetricLoads 1));
      exact (@Primitives.spec_loadWord _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricLoads 1) mc))) H).
    - unfold spec_load.
      intros [m mc] addr kind post H; apply (lift_sat (addMetricLoads 1));
      exact (@Primitives.spec_loadDouble _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricLoads 1) mc))) H).
    - unfold spec_store.
      intros [m mc] addr v kind post H; apply (lift_sat (addMetricStores 1));
      exact (@Primitives.spec_storeByte _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr v kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricStores 1) mc))) H).
    - unfold spec_store.
      intros [m mc] addr v kind post H; apply (lift_sat (addMetricStores 1));
      exact (@Primitives.spec_storeHalf _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr v kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricStores 1) mc))) H).
    - unfold spec_store.
      intros [m mc] addr v kind post H; apply (lift_sat (addMetricStores 1));
      exact (@Primitives.spec_storeWord _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr v kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricStores 1) mc))) H).
    - unfold spec_store.
      intros [m mc] addr v kind post H; apply (lift_sat (addMetricStores 1));
      exact (@Primitives.spec_storeDouble _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m addr v kind (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricStores 1) mc))) H).
    - 
      intros [m mc] post H; apply (lift_sat id);
      exact (@Primitives.spec_getPC _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m (fun u m' => post u (mkMetricRiscvMachine m' mc)) H).
    - 
      intros [m mc] v post H; apply (lift_sat (addMetricJumps 1));
      exact (@Primitives.spec_setPC _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m v (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricJumps 1) mc))) H).
    - 
      intros [m mc] post H; apply (lift_sat (addMetricInstructions 1));
      exact (@Primitives.spec_endCycleNormal _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m (fun u m' => post u (mkMetricRiscvMachine m' ((addMetricInstructions 1) mc))) H).
    - 
      intros [m mc] post e H; apply (lift_sat id);
      exact (@Primitives.spec_leakEvent _ _ _ _ _ _ IsRiscvMachineWithLeakage _ MinimalSatisfiesPrimitives m (fun u m' => post u (mkMetricRiscvMachine m' mc)) e H).
  Qed.
End PR.

#[global] Existing Instance Boot0PR_Prims.
Print Assumptions Boot0PR_Prims.
