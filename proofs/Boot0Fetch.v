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
From AizelinSBProofs Require Boot0.
From AizelinSBProofs Require Import Boot0Isa Boot0Metric.
Import riscv.Platform.RiscvMachine.
#[local] Existing Instances Boot0Isa.mem32 Boot0Isa.mem32_ok Boot0Isa.regs32 Boot0Isa.regs32_ok Boot0Isa.RV32I_bitwidth.
Open Scope Z_scope.
#[local] Existing Instance riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage.
#[local] Existing Instance riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams.

(** [A i = A 0 + 4 i]. *)
Lemma A_eq_A0 i : A i = Zmod.add (A 0) (bits.of_Z 32 (4 * i)).
Proof. Admitted.

(** L'instruction [ins] d'indice [k] du programme [prog] posé en [a0] est lisible, exécutable et se décode en [ins]. *)
Lemma FetchAt_of_program (mem : mem32) (xa : XAddrs) (a0 : bits 32) (prog : list Instruction)
  (R : mem32 -> Prop) (k : nat) (ins : Instruction) :
  nth_error prog k = Some ins ->
  decode RV32IM (encode ins) = ins ->
  subset (footpr (program RV32IM a0 prog)) (of_list xa) ->
  (program RV32IM a0 prog * R)%sep mem ->
  FetchAt mem xa (Zmod.add a0 (bits.of_Z 32 (4 * Z.of_nat k))) ins.
Proof. Admitted.

(** De [machine_ok] (avec [boot0_prog] posé en [A 0] dans [Rexec]) à [Inv]. *)
Lemma Inv_of_machine_ok (p_funcs stack_lo stack_hi : bits 32) (finstrs : list Instruction)
  (mH : mem32) (Rdata Rexec0 : mem32 -> Prop) (m : MRM) :
  @LowerPipeline.machine_ok RV32IM 32 _ regs32 mem32 (OState MRM) _ _ p_funcs stack_lo stack_hi finstrs mH Rdata
    (program RV32IM (A 0) Boot0.boot0_prog * Rexec0)%sep m ->
  Inv (getMachine m).
Proof. Admitted.
