(** Jalon 6a (iii), MOK : [regs_initialized] est préservé par un pas du modèle (copie de [Boot0Mono]/[Boot0MonoX] avec [RMono]). *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require compiler.FlatToRiscvCommon.
Require Import coqutil.Word.Bitwidth coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties.
Require coqutil.Map.Memory.
Require Import riscv.Spec.Primitives.
From AizelinSBProofs Require Import Boot0Isa.
From AizelinSBProofs Require Boot0Safe.
Import riscv.Platform.RiscvMachine.
#[local] Existing Instances Boot0Isa.mem32 Boot0Isa.mem32_ok Boot0Isa.regs32 Boot0Isa.regs32_ok Boot0Isa.RV32I_bitwidth.
Open Scope Z_scope.

Require Import compiler.regs_initialized.
Definition RMono (m m' : RM) : Prop := regs_initialized (getRegs m) -> regs_initialized (getRegs m').
Lemma RMono_refl m : RMono m m.
Proof. unfold RMono; auto. Qed.
Lemma RMono_trans m1 m2 m3 : RMono m1 m2 -> RMono m2 m3 -> RMono m1 m3.
Proof. unfold RMono; auto. Qed.
Lemma RMono_fields m m' : getRegs m' = getRegs m -> RMono m m'.
Proof. intros H. unfold RMono. rewrite H. auto. Qed.

Definition GoodR {A} (c : OState RM A) : Prop := forall m r m', c m = (r, m') -> RMono m m'.

Lemma GoodR_Return {A} (a : A) : GoodR (Return a).
Proof. intros m r m' H. cbn in H. inversion H; subst. apply RMono_refl. Qed.

Lemma GoodR_Bind {A B} (c : OState RM A) (f : A -> OState RM B) :
  GoodR c -> (forall a, GoodR (f a)) -> GoodR (Bind c f).
Proof.
  intros Hc Hf m r m' H. cbn in H.
  destruct (c m) as [ [a|] m1 ] eqn:E.
  - eapply RMono_trans; [exact (Hc _ _ _ E) | exact (Hf a _ _ _ H)].
  - inversion H; subst. exact (Hc _ _ _ E).
Qed.

Lemma GoodR_Bind_fail {A B} (c : OState RM A) (f : A -> OState RM B) :
  (forall m, c m = (None, m)) -> GoodR (Bind c f).
Proof.
  intros Hc m r m' H. cbn in H. rewrite (Hc m) in H. inversion H; subst. apply RMono_refl.
Qed.

(** * Primitives de [Minimal] *)
Ltac gnorm H := cbn in H; cbv [OStateOperations.put OStateOperations.get OStateOperations.fail_hard] in H; cbn in H.
Ltac gprim_rec H :=
  first [ match type of H with context [match ?x with _ => _ end] =>
            let E := fresh "E" in destruct x eqn:E; gnorm H; gprim_rec H end
        | (inversion H; subst; first [apply RMono_refl | (match goal with mm : RM |- _ => destruct mm end; apply RMono_fields; reflexivity)]) ].
Ltac gprim := intros m ? ? H; gnorm H; gprim_rec H.

Lemma GoodR_getRegister r : GoodR (@Spec.Machine.getRegister (OState RM) (bits 32) _ _ _ r).
Proof. gprim. Qed.
Lemma GoodR_setRegister r v : GoodR (@Spec.Machine.setRegister (OState RM) (bits 32) _ _ _ r v).
Proof.
  intros m r0 m' H. destruct m as [regs pc npc mem xa log tr]. gnorm H.
  destruct (Z.eq_dec r 0); [inversion H; subst; apply RMono_refl|].
  destruct ((0 <? r)%Z && (r <? 32)%Z)%bool; gnorm H; inversion H; subst; [|apply RMono_refl].
  unfold RMono; cbn [getRegs]. intros Hi. exact (@regs_initialized_put _ regs32 regs32_ok regs r v Hi).
Qed.
Lemma GoodR_getPC : GoodR (@Spec.Machine.getPC (OState RM) (bits 32) _ _ _).
Proof. gprim. Qed.
Lemma GoodR_setPC v : GoodR (@Spec.Machine.setPC (OState RM) (bits 32) _ _ _ v).
Proof. gprim. Qed.
Lemma GoodR_endCycleNormal : GoodR (@Spec.Machine.endCycleNormal (OState RM) (bits 32) _ _ _).
Proof. gprim. Qed.
Lemma GoodR_getCSRField f : GoodR (@Spec.Machine.getCSRField (OState RM) (bits 32) _ _ _ f).
Proof. gprim. Qed.
Lemma GoodR_getPrivMode : GoodR (@Spec.Machine.getPrivMode (OState RM) (bits 32) _ _ _).
Proof. gprim. Qed.

Lemma GoodR_loadByte k a : GoodR (@Spec.Machine.loadByte (OState RM) (bits 32) _ _ _ k a).
Proof. gprim. Qed.
Lemma GoodR_loadHalf k a : GoodR (@Spec.Machine.loadHalf (OState RM) (bits 32) _ _ _ k a).
Proof. gprim. Qed.
Lemma GoodR_loadWord k a : GoodR (@Spec.Machine.loadWord (OState RM) (bits 32) _ _ _ k a).
Proof. gprim. Qed.
Lemma GoodR_loadDouble k a : GoodR (@Spec.Machine.loadDouble (OState RM) (bits 32) _ _ _ k a).
Proof. gprim. Qed.
Lemma GoodR_setCSRField f v : GoodR (@Spec.Machine.setCSRField (OState RM) (bits 32) _ _ _ f v).
Proof. gprim. Qed.
Lemma GoodR_setPrivMode v : GoodR (@Spec.Machine.setPrivMode (OState RM) (bits 32) _ _ _ v).
Proof. gprim. Qed.
Lemma GoodR_fence a b : GoodR (@Spec.Machine.fence (OState RM) (bits 32) _ _ _ a b).
Proof. gprim. Qed.
Lemma GoodR_makeReservation a : GoodR (@Spec.Machine.makeReservation (OState RM) (bits 32) _ _ _ a).
Proof. gprim. Qed.
Lemma GoodR_clearReservation a : GoodR (@Spec.Machine.clearReservation (OState RM) (bits 32) _ _ _ a).
Proof. gprim. Qed.
Lemma GoodR_checkReservation a : GoodR (@Spec.Machine.checkReservation (OState RM) (bits 32) _ _ _ a).
Proof. gprim. Qed.
Lemma GoodR_endCycleEarly A : GoodR (@Spec.Machine.endCycleEarly (OState RM) (bits 32) _ _ _ A).
Proof. gprim. Qed.
Lemma GoodR_leakEvent e : GoodR (leakEvent e : OState RM unit).
Proof. gprim. Qed.

Lemma GoodR_storeN n kind a v : GoodR (@riscv.Platform.Minimal.storeN 32 _ mem32 regs32 n kind a v).
Proof.
  intros m r m' H. destruct m as [regs pc npc mem xa log tr].
  gnorm H. cbv [riscv.Platform.Minimal.fail_if_None] in H.
  destruct (riscv.Platform.Memory.store_bytes n mem a v) as [mem1|] eqn:E; gnorm H; inversion H; subst.
  - apply RMono_fields; reflexivity.
  - apply RMono_refl.
Qed.
Lemma GoodR_storeByte k a v : GoodR (@Spec.Machine.storeByte (OState RM) (bits 32) _ _ _ k a v).
Proof. exact (GoodR_storeN 1 k a v). Qed.
Lemma GoodR_storeHalf k a v : GoodR (@Spec.Machine.storeHalf (OState RM) (bits 32) _ _ _ k a v).
Proof. exact (GoodR_storeN 2 k a v). Qed.
(** [storeWord] de [MinimalLogging] : consigne le rangement dans [getLog], puis [storeN 4]. *)
Lemma GoodR_storeWord k a v : GoodR (@Spec.Machine.storeWord (OState RM) (bits 32) _ _ _ k a v).
Proof.
  intros m r m' H. destruct m as [regs pc npc mem xa log tr].
  gnorm H. cbv [riscv.Platform.Minimal.fail_if_None] in H.
  destruct (riscv.Platform.Memory.store_bytes 4 mem a v) as [mem1|] eqn:E; gnorm H; inversion H; subst.
  - apply RMono_fields; reflexivity.
  - apply RMono_fields; reflexivity.
Qed.
Lemma GoodR_storeDouble k a v : GoodR (@Spec.Machine.storeDouble (OState RM) (bits 32) _ _ _ k a v).
Proof. exact (GoodR_storeN 8 k a v). Qed.

Lemma GoodR_translate a b c : GoodR (@Spec.Machine.translate (OState RM) (bits 32) _ _ _ _ a b c).
Proof. gprim. Qed.
Lemma GoodR_flushTLB : GoodR (@Spec.Machine.flushTLB (OState RM) (bits 32) _ _ _ _).
Proof. gprim. Qed.

(** Suite : [Boot0MonoX.v] (clôture de [GoodR] sur [execute], [leakage_of_instr], [Run.run1], [stepf_mono], [stepf_nextpc]). *)

Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require riscv.Spec.Execute riscv.Spec.ExecuteI riscv.Spec.ExecuteI64 riscv.Spec.ExecuteM riscv.Spec.ExecuteM64 riscv.Spec.ExecuteCSR.
Require riscv.Spec.CSRSpec riscv.Spec.CSRGetSet.
Require compiler.FlatToRiscvCommon.
Import riscv.Platform.RiscvMachine.
#[local] Existing Instances Boot0Isa.mem32 Boot0Isa.mem32_ok Boot0Isa.regs32 Boot0Isa.regs32_ok Boot0Isa.RV32I_bitwidth.
Open Scope Z_scope.
(** [Run.run1 RV32IM : OState RM unit] utilise l'instance de [Minimal] ([RVP IsRiscvMachineWithLeakage]), pas celle de [MinimalLogging]
    (qui consigne les accès dans [getLog]) : on rend la première prioritaire ; les deux sont [GoodR] (seuls [loadWord]/[storeWord] diffèrent). *)
#[local] Existing Instance riscv.Platform.Minimal.IsRiscvMachine.

Lemma GoodR_loadWordM k a : GoodR (@Spec.Machine.loadWord (OState RM) (bits 32) _ _ _ k a).
Proof. gprim. Qed.
Lemma GoodR_storeWordM k a v : GoodR (@Spec.Machine.storeWord (OState RM) (bits 32) _ _ _ k a v).
Proof. exact (GoodR_storeN 4 k a v). Qed.

Ltac gunf := cbv beta iota zeta delta [Execute.execute ExecuteI.execute ExecuteI64.execute ExecuteM.execute ExecuteM64.execute
  ExecuteCSR.execute ExecuteCSR.checkPermissions Spec.Machine.getXLEN Spec.Machine.raiseException Spec.Machine.raiseExceptionWithInfo Monads.when CSRSpec.getCSR CSRSpec.setCSR
  CSRGetSet.getCSR CSRGetSet.setCSR CSRGetSet.getCSR_SStatus CSRGetSet.setCSR_SStatus LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_M64
  LeakageOfInstr.leakage_of_instr_M LeakageOfInstr.leakage_of_instr_I64 LeakageOfInstr.leakage_of_instr_I].
(** Dispatch par tête syntaxique (un [apply] de chaque lemme sur le mauvais but déplie les instances : très lent). *)
Lemma GoodR_getCSR_Time : GoodR (@Spec.Machine.getCSR_Time (OState RM) (bits 32) _ _ _ _).
Proof. cbv [Spec.Machine.getCSR_Time Spec.Machine.DefaultRiscvState]; gprim. Qed.
Lemma GoodR_getCSR_Cycle : GoodR (@Spec.Machine.getCSR_Cycle (OState RM) (bits 32) _ _ _ _).
Proof. cbv [Spec.Machine.getCSR_Cycle Spec.Machine.DefaultRiscvState]; gprim. Qed.
Lemma GoodR_getCSR_InstRet : GoodR (@Spec.Machine.getCSR_InstRet (OState RM) (bits 32) _ _ _ _).
Proof. cbv [Spec.Machine.getCSR_InstRet Spec.Machine.DefaultRiscvState]; gprim. Qed.
Ltac good :=
  match goal with
  | |- GoodR (Bind _ _) => apply GoodR_Bind; [ good | let a := fresh "a" in intros a; good ]
  | |- GoodR (Return _) => apply GoodR_Return
  | |- GoodR (Spec.Machine.getRegister _) => apply GoodR_getRegister
  | |- GoodR (Spec.Machine.setRegister _ _) => apply GoodR_setRegister
  | |- GoodR Spec.Machine.getPC => apply GoodR_getPC
  | |- GoodR (Spec.Machine.setPC _) => apply GoodR_setPC
  | |- GoodR (Spec.Machine.loadByte _ _) => apply GoodR_loadByte
  | |- GoodR (Spec.Machine.loadHalf _ _) => apply GoodR_loadHalf
  | |- GoodR (Spec.Machine.loadWord _ _) => first [ apply GoodR_loadWordM | apply GoodR_loadWord ]
  | |- GoodR (Spec.Machine.loadDouble _ _) => apply GoodR_loadDouble
  | |- GoodR (Spec.Machine.storeByte _ _ _) => apply GoodR_storeByte
  | |- GoodR (Spec.Machine.storeHalf _ _ _) => apply GoodR_storeHalf
  | |- GoodR (Spec.Machine.storeWord _ _ _) => first [ apply GoodR_storeWordM | apply GoodR_storeWord ]
  | |- GoodR (Spec.Machine.storeDouble _ _ _) => apply GoodR_storeDouble
  | |- GoodR Spec.Machine.endCycleNormal => apply GoodR_endCycleNormal
  | |- GoodR (Spec.Machine.endCycleEarly _) => apply GoodR_endCycleEarly
  | |- GoodR (Spec.Machine.getCSRField _) => apply GoodR_getCSRField
  | |- GoodR (Spec.Machine.setCSRField _ _) => apply GoodR_setCSRField
  | |- GoodR Spec.Machine.getPrivMode => apply GoodR_getPrivMode
  | |- GoodR (Spec.Machine.setPrivMode _) => apply GoodR_setPrivMode
  | |- GoodR (Spec.Machine.fence _ _) => apply GoodR_fence
  | |- GoodR (Spec.Machine.translate _ _ _) => apply GoodR_translate
  | |- GoodR Spec.Machine.flushTLB => apply GoodR_flushTLB
  | |- GoodR Spec.Machine.getCSR_Time => apply GoodR_getCSR_Time
  | |- GoodR Spec.Machine.getCSR_Cycle => apply GoodR_getCSR_Cycle
  | |- GoodR Spec.Machine.getCSR_InstRet => apply GoodR_getCSR_InstRet
  | |- GoodR (Spec.Machine.makeReservation _) => apply GoodR_makeReservation
  | |- GoodR (Spec.Machine.clearReservation _) => apply GoodR_clearReservation
  | |- GoodR (Spec.Machine.checkReservation _) => apply GoodR_checkReservation
  | |- GoodR (leakEvent _) => apply GoodR_leakEvent
  | |- GoodR (match ?x with _ => _ end) => destruct x; good
  | |- ?g => idtac "STUCK" g; fail
  end.

Lemma GoodR_executeI i : GoodR (ExecuteI.execute i : OState RM unit).
Proof. destruct i; gunf; good. Qed.
Lemma GoodR_executeI64 i : GoodR (ExecuteI64.execute i : OState RM unit).
Proof. destruct i; gunf; good. Qed.
Lemma GoodR_executeM i : GoodR (ExecuteM.execute i : OState RM unit).
Proof. destruct i; gunf; good. Qed.
Lemma GoodR_executeM64 i : GoodR (ExecuteM64.execute i : OState RM unit).
Proof. destruct i; gunf; good. Qed.
Lemma GoodR_executeCSR i : GoodR (ExecuteCSR.execute i : OState RM unit).
Proof. destruct i; gunf; good. Qed.

Lemma GoodR_execute i : GoodR (Execute.execute i : OState RM unit).
Proof.
  destruct i;
    first [ exact (GoodR_executeI _) | exact (GoodR_executeM _) | exact (GoodR_executeI64 _) | exact (GoodR_executeM64 _)
          | exact (GoodR_executeCSR _) | (gunf; good) ].
Qed.

Lemma GoodR_leakage i : GoodR (leakage_of_instr (@Spec.Machine.getRegister (OState RM) (bits 32) _ _ _) i).
Proof. destruct i; gunf; good. Qed.

Lemma GoodR_run1 : GoodR (Run.run1 RV32IM : OState RM unit).
Proof.
  unfold Run.run1.
  apply GoodR_Bind; [apply GoodR_getPC | intros pc].
  apply GoodR_Bind; [apply GoodR_leakEvent | intros u1].
  apply GoodR_Bind; [apply GoodR_loadWordM | intros inst]. cbv zeta.
  apply GoodR_Bind; [apply GoodR_leakage | intros le].
  apply GoodR_Bind; [apply GoodR_leakEvent | intros u2].
  apply GoodR_Bind; [apply GoodR_execute | intros u3].
  apply GoodR_endCycleNormal.
Qed.


Lemma stepf_regs m m' : stepf m = Some m' -> RMono m m'.
Proof.
  unfold stepf. destruct ((Run.run1 RV32IM : OState RM unit) m) as [ [u|] m1 ] eqn:E; intros H; [|discriminate].
  inversion H; subst. exact (GoodR_run1 m _ _ E).
Qed.

Lemma steps_regs n (s s' : RM) : Boot0Safe.steps RM stepf n s = Some s' -> regs_initialized (getRegs s) -> regs_initialized (getRegs s').
Proof.
  revert s. induction n as [|n IH]; intros s H Hi; cbn in H.
  - inversion H; subst. exact Hi.
  - destruct (stepf s) as [s1|] eqn:E; [|discriminate]. eapply IH; [exact H|]. exact (stepf_regs _ _ E Hi).
Qed.
Print Assumptions steps_regs.
