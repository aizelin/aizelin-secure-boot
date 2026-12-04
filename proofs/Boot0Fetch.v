(** Jalon 6a (ii) (4b), pièce (2) : de [machine_ok] (conclusion de [Boot0Verify.verify_run]) à [Boot0Isa.Inv].
    [FetchAt_of_program] : si l'état contient [program RV32IM a0 prog] (et son empreinte est exécutable), l'instruction d'indice
    [k] de [prog] est lisible, exécutable et se décode en elle-même à l'adresse [a0 + 4 k] ([FetchAt]).
    [Inv_of_machine_ok] : avec [Rexec := program RV32IM (A 0) boot0_prog * Rexec0] dans [machine_ok], l'état [getMachine m] vérifie
    [Inv] (nextPc = pc + 4, et [FetchAt] aux indices 61, 62, 63, 64 de [boot0_prog]). *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimal.
Require Import bedrock2.Array bedrock2.footpr bedrock2.Scalars.
Require Import compiler.SeparationLogic compiler.LowerPipeline.
Require compiler.FlatToRiscvCommon.
Require compiler.GoFlatToRiscv riscv.Proofs.DecodeEncode riscv.Proofs.EncodeBound.
Require Import coqutil.Map.OfListWord coqutil.Map.SeparationMemory coqutil.Map.Properties coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import coqutil.Tactics.Tactics coqutil.Z.Lia compiler.DivisibleBy4.
From AizelinSBProofs Require Boot0.
From AizelinSBProofs Require Import Boot0Isa Boot0Metric.
Import riscv.Platform.RiscvMachine.
#[local] Existing Instances Boot0Isa.mem32 Boot0Isa.mem32_ok Boot0Isa.regs32 Boot0Isa.regs32_ok Boot0Isa.RV32I_bitwidth.
Open Scope Z_scope.
#[local] Existing Instance riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage.
#[local] Existing Instance riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams.

(** Variantes sans les hypothèses de section inutiles de [GoFlatToRiscv.ptsto_instr_subset_to_isXAddr4] (monade, primitives :
    l'instance [MetricMinimalSatisfiesMetricPrimitives] y est [Admitted] dans riscv-coq) ni [iff1ToEq] (axiome d'extensionnalité
    des propositions) de [footpr.shrink_footpr_subset]. *)
Section Local.
  Context {width : Z} {BW : Bitwidth width} {mem : map.map (bits width) Init.Byte.byte} {mem_ok : map.ok mem}.
  Context (iset : Decode.InstructionSet).
  Local Arguments Z.of_nat: simpl never.
  Local Arguments Z.mul: simpl never.
  Local Arguments Z.add: simpl never.
  Local Arguments LittleEndianList.le_split : simpl never.
  Lemma ptsto_instr_subset_isXAddr4 : forall (a : bits width) i xAddrs,
      subset (footpr (ptsto_instr iset a i)) (of_list xAddrs) -> isXAddr4 a xAddrs.
  Proof.
    unfold isXAddr4, ptsto_instr, truncated_scalar, sepclause_of_map. simpl.
    cbv [footpr footprint_underapprox subset elem_of of_list isXAddr1]; simpl; intros.
    ssplit; apply H; clear H; intros; extract_ex1_and_emp_in_hyps; subst; rewrite (OfListWord.map.get_of_list_word_at width_pos).
    all : destruct nth_error eqn:E; eauto; apply nth_error_None in E;
      rewrite LittleEndianList.length_le_split, ?word.word_sub_add_l_same_l,
        ?(word.unsigned_sub_nowrap _ _ width_pos), ?bits.unsigned_of_Z_small,
        ?(bits.unsigned_1 (proj2 (Z.le_succ_l 0 _) width_pos)) in E; try lia.
    all : destruct width_cases; subst width; clear; lia.
  Qed.
End Local.

Lemma footpr_shrink (P Q R : mem32 -> Prop) (X : bits 32 -> Prop) :
  subset (footpr Q) X -> iff1 Q (sep P R) -> subset (footpr P) X.
Proof.
  intros H1 H2. eapply footpr_sep_subset_l. intros a Ha. apply H1.
  unfold footpr, footprint_underapprox in *. intros m Hm. apply Ha. apply H2. exact Hm.
Qed.

(** [A i = A 0 + 4 i]. *)
Lemma A_eq_A0 i : A i = Zmod.add (A 0) (bits.of_Z 32 (4 * i)).
Proof.
  unfold A, Boot0Isa.addr_of, Boot0.addr_of. apply Zmod.unsigned_inj.
  rewrite Zmod.unsigned_add, !Zmod.unsigned_of_Z.
  rewrite Z.mul_0_r, Z.add_0_r.
  rewrite <- Zdiv.Zplus_mod. f_equal.
Qed.

(** L'instruction [ins] d'indice [k] du programme [prog] posé en [a0] est lisible, exécutable et se décode en [ins]. *)
Lemma FetchAt_of_program (mem : mem32) (xa : XAddrs) (a0 : bits 32) (prog : list Instruction)
  (R : mem32 -> Prop) (k : nat) (ins : Instruction) :
  nth_error prog k = Some ins ->
  decode RV32IM (encode ins) = ins ->
  subset (footpr (program RV32IM a0 prog)) (of_list xa) ->
  (program RV32IM a0 prog * R)%sep mem ->
  FetchAt mem xa (Zmod.add a0 (bits.of_Z 32 (4 * Z.of_nat k))) ins.
Proof.
  intros Hnth Hdec Hsub Hsep.
  apply nth_error_split in Hnth as [ l1 [ l2 [ Hprog Hlen ] ] ].
  subst prog k.
  assert (Hu : Zmod.unsigned (4 : bits 32) = 4) by (vm_compute; reflexivity).
  set (a' := Zmod.add a0 (bits.of_Z 32 (Zmod.unsigned (4 : bits 32) * Z.of_nat (length l1)))).
  assert (Ha' : a' = Zmod.add a0 (bits.of_Z 32 (4 * Z.of_nat (length l1)))) by (subst a'; rewrite Hu; reflexivity).
  assert (Hiff : iff1 (program RV32IM a0 (l1 ++ ins :: l2))
    (ptsto_instr RV32IM a' ins * (program RV32IM a0 l1 * program RV32IM (Zmod.add a' 4) l2))%sep).
  { unfold program. etransitivity; [apply array_append|].
    rewrite array_cons. ecancel. }
  rewrite <- Ha'.
  split.
  - apply isXAddr4B_true.
    refine (@ptsto_instr_subset_isXAddr4 32 _ mem32 _ RV32IM a' ins xa _).
    eapply footpr_shrink; [exact Hsub | exact Hiff].
  - exists (LittleEndianList.le_combine (LittleEndianList.le_split 4 (encode ins))).
    split.
    + refine (@SeparationMemory.load_Z_of_sep 32 ltac:(lia) mem32 _ (LittleEndianList.le_split 4 (encode ins)) a' 4%nat
        (emp (verify ins RV32IM \/ valid_InvalidInstruction ins) * emp (Zmod.unsigned a' mod 4 = 0) *
          (program RV32IM a0 l1 * program RV32IM (Zmod.add a' 4) l2) * R)%sep mem _ _ _).
      * seprewrite_in Hiff Hsep. unfold ptsto_instr in Hsep.
        ecancel_assumption.
      * apply LittleEndianList.length_le_split.
      * vm_compute. intros; discriminate.
    + rewrite LittleEndianList.le_combine_split.
      pose proof (EncodeBound.encode_range ins) as Hr.
      rewrite Zmod.unsigned_of_Z. cbn [Z.of_nat].
      replace (Z.pos (Pos.of_succ_nat 3) * 8) with 32 by reflexivity.
      replace (2 ^ (8 * Z.pos (Pos.of_succ_nat 3))) with (2 ^ 32) by reflexivity.
      rewrite Z.mod_mod by (vm_compute; congruence).
      rewrite Z.mod_small by exact Hr. exact Hdec.
Qed.

(** De [machine_ok] (avec [boot0_prog] posé en [A 0] dans [Rexec]) à [Inv]. *)
Lemma Inv_of_machine_ok (p_funcs stack_lo stack_hi : bits 32) (finstrs : list Instruction)
  (mH : mem32) (Rdata Rexec0 : mem32 -> Prop) (m : MRM) :
  @LowerPipeline.machine_ok RV32IM 32 _ regs32 mem32 (OState MRM) _ _ p_funcs stack_lo stack_hi finstrs mH Rdata
    (program RV32IM (A 0) Boot0.boot0_prog * Rexec0)%sep m ->
  Inv (getMachine m).
Proof.
  intros (Hsep & Hsub & _ & Hnext & _).
  cbn [getMem getXAddrs] in *.
  assert (Hsub0 : subset (footpr (program RV32IM (A 0) Boot0.boot0_prog)) (of_list (getXAddrs (getMachine m)))).
  { eapply footpr_shrink; [exact Hsub|]. ecancel. }
  assert (Hsep0 : (program RV32IM (A 0) Boot0.boot0_prog *
    (program RV32IM p_funcs finstrs * mem_available stack_lo stack_hi * Rdata * Rexec0 * eq mH))%sep (getMem (getMachine m))).
  { ecancel_assumption. }
  clear Hsep Hsub.
  unfold Inv, FetchI. refine (conj _ (conj _ (conj _ (conj _ _)))).
  - rewrite Hnext. reflexivity.
  - rewrite A_eq_A0.
    exact (FetchAt_of_program _ _ _ Boot0.boot0_prog _ 61%nat _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Hsub0 Hsep0).
  - rewrite A_eq_A0.
    exact (FetchAt_of_program _ _ _ Boot0.boot0_prog _ 62%nat _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Hsub0 Hsep0).
  - rewrite A_eq_A0.
    exact (FetchAt_of_program _ _ _ Boot0.boot0_prog _ 63%nat _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Hsub0 Hsep0).
  - rewrite A_eq_A0.
    exact (FetchAt_of_program _ _ _ Boot0.boot0_prog _ 64%nat _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) Hsub0 Hsep0).
Qed.

Print Assumptions A_eq_A0.
Print Assumptions FetchAt_of_program.
Print Assumptions Inv_of_machine_ok.
