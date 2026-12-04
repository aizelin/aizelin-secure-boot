(** Jalon 6a (ii) 3 (suite) : clôture de [Good] (voir [Boot0Mono.v]) sur [execute] (RV32IM + CSR) et sur [Run.run1 RV32IM] :
    un pas de [stepf] ne fait que retirer des xaddrs et ne change que les octets qu'il retire. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require riscv.Spec.Execute riscv.Spec.ExecuteI riscv.Spec.ExecuteI64 riscv.Spec.ExecuteM riscv.Spec.ExecuteM64 riscv.Spec.ExecuteCSR.
Require riscv.Spec.CSRSpec riscv.Spec.CSRGetSet.
Require compiler.FlatToRiscvCommon.
From AizelinSBProofs Require Import Boot0Isa Boot0Mono.
Import riscv.Platform.RiscvMachine.
#[local] Existing Instances Boot0Isa.mem32 Boot0Isa.mem32_ok Boot0Isa.regs32 Boot0Isa.regs32_ok Boot0Isa.RV32I_bitwidth.
Open Scope Z_scope.
(** [Run.run1 RV32IM : OState RM unit] utilise l'instance de [Minimal] ([RVP IsRiscvMachineWithLeakage]), pas celle de [MinimalLogging]
    (qui consigne les accès dans [getLog]) : on rend la première prioritaire ; les deux sont [Good] (seuls [loadWord]/[storeWord] diffèrent). *)
#[local] Existing Instance riscv.Platform.Minimal.IsRiscvMachine.

Lemma Good_loadWordM k a : Good (@Spec.Machine.loadWord (OState RM) (bits 32) _ _ _ k a).
Proof. gprim. Qed.
Lemma Good_storeWordM k a v : Good (@Spec.Machine.storeWord (OState RM) (bits 32) _ _ _ k a v).
Proof. exact (Good_storeN 4 k a v). Qed.

Ltac gunf := cbv beta iota zeta delta [Execute.execute ExecuteI.execute ExecuteI64.execute ExecuteM.execute ExecuteM64.execute
  ExecuteCSR.execute ExecuteCSR.checkPermissions Spec.Machine.getXLEN Spec.Machine.raiseException Spec.Machine.raiseExceptionWithInfo Monads.when CSRSpec.getCSR CSRSpec.setCSR
  CSRGetSet.getCSR CSRGetSet.setCSR CSRGetSet.getCSR_SStatus CSRGetSet.setCSR_SStatus LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_M64
  LeakageOfInstr.leakage_of_instr_M LeakageOfInstr.leakage_of_instr_I64 LeakageOfInstr.leakage_of_instr_I].
(** Dispatch par tête syntaxique (un [apply] de chaque lemme sur le mauvais but déplie les instances : très lent). *)
Lemma Good_getCSR_Time : Good (@Spec.Machine.getCSR_Time (OState RM) (bits 32) _ _ _ _).
Proof. cbv [Spec.Machine.getCSR_Time Spec.Machine.DefaultRiscvState]; gprim. Qed.
Lemma Good_getCSR_Cycle : Good (@Spec.Machine.getCSR_Cycle (OState RM) (bits 32) _ _ _ _).
Proof. cbv [Spec.Machine.getCSR_Cycle Spec.Machine.DefaultRiscvState]; gprim. Qed.
Lemma Good_getCSR_InstRet : Good (@Spec.Machine.getCSR_InstRet (OState RM) (bits 32) _ _ _ _).
Proof. cbv [Spec.Machine.getCSR_InstRet Spec.Machine.DefaultRiscvState]; gprim. Qed.
Ltac good :=
  match goal with
  | |- Good (Bind _ _) => apply Good_Bind; [ good | let a := fresh "a" in intros a; good ]
  | |- Good (Return _) => apply Good_Return
  | |- Good (Spec.Machine.getRegister _) => apply Good_getRegister
  | |- Good (Spec.Machine.setRegister _ _) => apply Good_setRegister
  | |- Good Spec.Machine.getPC => apply Good_getPC
  | |- Good (Spec.Machine.setPC _) => apply Good_setPC
  | |- Good (Spec.Machine.loadByte _ _) => apply Good_loadByte
  | |- Good (Spec.Machine.loadHalf _ _) => apply Good_loadHalf
  | |- Good (Spec.Machine.loadWord _ _) => first [ apply Good_loadWordM | apply Good_loadWord ]
  | |- Good (Spec.Machine.loadDouble _ _) => apply Good_loadDouble
  | |- Good (Spec.Machine.storeByte _ _ _) => apply Good_storeByte
  | |- Good (Spec.Machine.storeHalf _ _ _) => apply Good_storeHalf
  | |- Good (Spec.Machine.storeWord _ _ _) => first [ apply Good_storeWordM | apply Good_storeWord ]
  | |- Good (Spec.Machine.storeDouble _ _ _) => apply Good_storeDouble
  | |- Good Spec.Machine.endCycleNormal => apply Good_endCycleNormal
  | |- Good (Spec.Machine.endCycleEarly _) => apply Good_endCycleEarly
  | |- Good (Spec.Machine.getCSRField _) => apply Good_getCSRField
  | |- Good (Spec.Machine.setCSRField _ _) => apply Good_setCSRField
  | |- Good Spec.Machine.getPrivMode => apply Good_getPrivMode
  | |- Good (Spec.Machine.setPrivMode _) => apply Good_setPrivMode
  | |- Good (Spec.Machine.fence _ _) => apply Good_fence
  | |- Good (Spec.Machine.translate _ _ _) => apply Good_translate
  | |- Good Spec.Machine.flushTLB => apply Good_flushTLB
  | |- Good Spec.Machine.getCSR_Time => apply Good_getCSR_Time
  | |- Good Spec.Machine.getCSR_Cycle => apply Good_getCSR_Cycle
  | |- Good Spec.Machine.getCSR_InstRet => apply Good_getCSR_InstRet
  | |- Good (Spec.Machine.makeReservation _) => apply Good_makeReservation
  | |- Good (Spec.Machine.clearReservation _) => apply Good_clearReservation
  | |- Good (Spec.Machine.checkReservation _) => apply Good_checkReservation
  | |- Good (leakEvent _) => apply Good_leakEvent
  | |- Good (match ?x with _ => _ end) => destruct x; good
  | |- ?g => idtac "STUCK" g; fail
  end.

Lemma Good_executeI i : Good (ExecuteI.execute i : OState RM unit).
Proof. destruct i; gunf; good. Qed.
Lemma Good_executeI64 i : Good (ExecuteI64.execute i : OState RM unit).
Proof. destruct i; gunf; good. Qed.
Lemma Good_executeM i : Good (ExecuteM.execute i : OState RM unit).
Proof. destruct i; gunf; good. Qed.
Lemma Good_executeM64 i : Good (ExecuteM64.execute i : OState RM unit).
Proof. destruct i; gunf; good. Qed.
Lemma Good_executeCSR i : Good (ExecuteCSR.execute i : OState RM unit).
Proof. destruct i; gunf; good. Qed.

Lemma Good_execute i : Good (Execute.execute i : OState RM unit).
Proof.
  destruct i;
    first [ exact (Good_executeI _) | exact (Good_executeM _) | exact (Good_executeI64 _) | exact (Good_executeM64 _)
          | exact (Good_executeCSR _) | (gunf; good) ].
Qed.

Lemma Good_leakage i : Good (leakage_of_instr (@Spec.Machine.getRegister (OState RM) (bits 32) _ _ _) i).
Proof. destruct i; gunf; good. Qed.

Lemma Good_run1 : Good (Run.run1 RV32IM : OState RM unit).
Proof.
  unfold Run.run1.
  apply Good_Bind; [apply Good_getPC | intros pc].
  apply Good_Bind; [apply Good_leakEvent | intros u1].
  apply Good_Bind; [apply Good_loadWordM | intros inst]. cbv zeta.
  apply Good_Bind; [apply Good_leakage | intros le].
  apply Good_Bind; [apply Good_leakEvent | intros u2].
  apply Good_Bind; [apply Good_execute | intros u3].
  apply Good_endCycleNormal.
Qed.
Print Assumptions Good_run1.

(** * Après un pas, [nextPc = pc + 4] : le dernier effet de [run1] est [endCycleNormal]. *)
Definition EndsNorm (c : OState RM unit) : Prop :=
  forall m r m', c m = (r, m') -> r <> None -> getNextPc m' = Zmod.add (getPc m') 4.

Lemma EndsNorm_Bind {A} (c : OState RM A) (f : A -> OState RM unit) :
  (forall a, EndsNorm (f a)) -> EndsNorm (Bind c f).
Proof.
  intros Hf m r m' H Hr. cbn in H.
  destruct (c m) as [ [a|] m1 ] eqn:E.
  - exact (Hf a _ _ _ H Hr).
  - inversion H; subst. contradiction.
Qed.

Lemma EndsNorm_endCycleNormal : EndsNorm (@Spec.Machine.endCycleNormal (OState RM) (bits 32) _ _ _).
Proof.
  intros m r m' H Hr. destruct m as [regs pc npc mem xa log tr]. gnorm H. inversion H; subst. reflexivity.
Qed.

Lemma EndsNorm_run1 : EndsNorm (Run.run1 RV32IM : OState RM unit).
Proof.
  unfold Run.run1.
  repeat match goal with
         | |- EndsNorm (Bind _ _) => apply EndsNorm_Bind; intros ?
         | |- EndsNorm (let _ := _ in _) => progress cbv zeta
         end.
  apply EndsNorm_endCycleNormal.
Qed.

Lemma stepf_nextpc m m' : stepf m = Some m' -> getNextPc m' = Zmod.add (getPc m') 4.
Proof.
  unfold stepf. destruct ((Run.run1 RV32IM : OState RM unit) m) as [ [u|] m1 ] eqn:E; intros H; [|discriminate].
  inversion H; subst. exact (EndsNorm_run1 m (Some u) m' E ltac:(discriminate)).
Qed.
Print Assumptions stepf_nextpc.

(** Un pas de [stepf] ne fait que retirer des xaddrs et ne change que les octets retirés (consommé par [jump_safe_tail_isa]). *)
Lemma stepf_mono m m' : stepf m = Some m' -> Mono m m'.
Proof.
  unfold stepf. destruct ((Run.run1 RV32IM : OState RM unit) m) as [ [u|] m1 ] eqn:E; intros H; [|discriminate].
  inversion H; subst. exact (Good_run1 m _ _ E).
Qed.
Print Assumptions stepf_mono.
