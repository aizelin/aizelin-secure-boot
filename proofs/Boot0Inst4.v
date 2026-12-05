(** Jalon 6a (iii), fin : réglages 40-41 et 52-59 de [boot0]. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties coqutil.Word.Properties.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require compiler.FlatToRiscvCommon.
From AizelinSBProofs Require Import Boot0Isa Boot0Steps Boot0Loop Boot0Copy Boot0Inst Boot0Inst2.
From AizelinSBProofs Require Boot0.
Import Boot0 (hi20, lo12, LUI, ADDLO, sp, t0, t1, t2, KC).
Open Scope Z_scope.
Local Existing Instance Boot0Copy.mem32.
Local Existing Instance Boot0Copy.mem32_ok.
Local Existing Instance Boot0Copy.regs32.
Local Existing Instance Boot0Copy.regs32_ok.
Local Instance RV32I_bitwidth: FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.
Import riscv.Platform.RiscvMachine.

Local Arguments W : simpl never.
Local Arguments map.put : simpl never. Local Arguments map.get : simpl never.
Local Arguments Boot0.KC : simpl never. Local Arguments Boot0.CRED : simpl never. Local Arguments Boot0.TAB : simpl never.
Local Arguments Boot0.CST : simpl never. Local Arguments Boot0.PBUF : simpl never. Local Arguments Boot0.PS : simpl never.
Local Arguments Boot0.PW : simpl never. Local Arguments Boot0.VERIFY : simpl never.
Ltac neq := unfold Boot0.x0, Boot0.ra, Boot0.sp, Boot0.t0, Boot0.t1, Boot0.t2, Boot0.a0, Boot0.a1, Boot0.a2, Boot0.a3, Boot0.a4, Boot0.t3, Boot0.t4, Boot0.t5, Boot0.t6; lia.
Tactic Notation "gp" := repeat (rewrite map.get_put_same || (rewrite map.get_put_diff by neq)).

Lemma W_sub a b : Zmod.sub (W a) (W b) = W (a - b).
Proof. unfold W. rewrite Zmod.of_Z_sub. reflexivity. Qed.

(** * Réglages 40-41 : [t0 = TAB + 4] *)
Lemma stageUa_regs (regs : regs32) : exists regs', sexec (slice 40 2) regs = Some regs' /\
    map.get regs' 5 = Some (W (Boot0.TAB + 4)) /\ forall r, r <> 5 -> map.get regs' r = map.get regs r.
Proof.
  assert (Hs : slice 40 2 = [LUI t0 (Boot0.TAB + 4); ADDLO t0 (Boot0.TAB + 4)]) by (vm_compute; reflexivity).
  rewrite Hs. unfold LUI, ADDLO.
  eexists; split.
  { cbn [sexec sx1]; cbn. gp. reflexivity. }
  refine (conj _ _).
  - gp. rewrite const_ok. reflexivity.
  - intros r H5. gp. reflexivity.
Qed.

Lemma stageUa (m : mem32) x regs log k : CodeF m x ->
  exists regs' k', Boot0Safe.steps RM stepf 2 (SM regs (Boot0.addr_of 40) m x log k) = Some (SM regs' (Boot0.addr_of 42) m x log k') /\
    map.get regs' 5 = Some (W (Boot0.TAB + 4)) /\ forall r, r <> 5 -> map.get regs' r = map.get regs r.
Proof.
  intros HC. exact (stage_go _ m x 40 2 regs log k HC ltac:(vm_compute; reflexivity) (stageUa_regs regs)).
Qed.

(** * Réglages 52-59 : arguments de [verify] *)
Lemma stageV_regs (regs : regs32) e : map.get regs 6 = Some (W e) -> exists regs', sexec (slice 52 8) regs = Some regs' /\
    map.get regs' 10 = Some (W Boot0.PBUF) /\ map.get regs' 11 = Some (W (e - Boot0.PBUF)) /\
    map.get regs' 12 = Some (W Boot0.PS) /\ map.get regs' 13 = Some (W Boot0.CST) /\ map.get regs' 14 = Some (W 16384) /\
    forall r, r <> 10 -> r <> 11 -> r <> 12 -> r <> 13 -> r <> 14 -> map.get regs' r = map.get regs r.
Proof.
  intros G6.
  assert (Hs : slice 52 8 = [LUI Boot0.a0 Boot0.PBUF; ADDLO Boot0.a0 Boot0.PBUF; I_ (Sub Boot0.a1 t1 Boot0.a0);
     LUI Boot0.a2 Boot0.PS; ADDLO Boot0.a2 Boot0.PS; LUI Boot0.a3 Boot0.CST; ADDLO Boot0.a3 Boot0.CST; I_ (Lui Boot0.a4 0x4000)])
    by (vm_compute; reflexivity).
  rewrite Hs. unfold LUI, ADDLO.
  assert (G6' : map.get regs Boot0.t1 = Some (W e)) by exact G6.
  eexists; split.
  { cbn [sexec sx1]; cbn. gp. setoid_rewrite G6'. gp. reflexivity. }
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - gp. rewrite const_ok. reflexivity.
  - gp. rewrite const_ok. rewrite W_sub. reflexivity.
  - gp. rewrite const_ok. reflexivity.
  - gp. rewrite const_ok. reflexivity.
  - gp. reflexivity.
  - intros r H1 H2 H3 H4 H5. gp. reflexivity.
Qed.

Lemma stageV (m : mem32) x regs log k e : CodeF m x -> map.get regs 6 = Some (W e) ->
  exists regs' k', Boot0Safe.steps RM stepf 8 (SM regs (Boot0.addr_of 52) m x log k) = Some (SM regs' (Boot0.addr_of 60) m x log k') /\
    map.get regs' 10 = Some (W Boot0.PBUF) /\ map.get regs' 11 = Some (W (e - Boot0.PBUF)) /\
    map.get regs' 12 = Some (W Boot0.PS) /\ map.get regs' 13 = Some (W Boot0.CST) /\ map.get regs' 14 = Some (W 16384) /\
    forall r, r <> 10 -> r <> 11 -> r <> 12 -> r <> 13 -> r <> 14 -> map.get regs' r = map.get regs r.
Proof.
  intros HC G6. exact (stage_go _ m x 52 8 regs log k HC ltac:(vm_compute; reflexivity) (stageV_regs regs e G6)).
Qed.
Print Assumptions stageV.
