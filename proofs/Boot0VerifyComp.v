(** Jalon 6a (ii) (4b), pièce 1 : l'égalité [compile compile_ext_call fs_total = RES] ([Ed25519J5Size.RES], image RV32IM de la
    table complète). [RES] est un terme clos figé par [vm_compute] dans [Ed25519J5Size.v] sans trace de la compilation ; cette
    égalité est donc recalculée ici une seule fois (environ 2 minutes), dans un fichier à part pour que les preuves de
    [Boot0Verify.v] n'aient pas à la refaire. Aucun axiome, aucun [Admitted]. *)
Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import compiler.util.Common.
Require Import riscv.Platform.MinimalLogging bedrock2.MetricLogging riscv.Platform.MetricMinimal.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList coqutil.Tactics.fwd.
Require Import compiler.MemoryLayout compiler.StringNameGen riscv.Utility.InstructionCoercions.
Require Import compiler.Spilling compiler.RegAlloc compiler.DeadCodeElimDef compiler.UseImmediateDef compiler.FlattenExprDef compiler.FitsStack.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
From AizelinSBProofs Require Import Ed25519Table Ed25519J5Size.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.

Local Existing Instance coqutil.Map.SortedListString.map.
Local Existing Instance coqutil.Map.SortedListString.ok.
Local Instance mem32 : map.map (bits 32) Init.Byte.byte := SortedListWord.map 32 byte.
Local Instance mem32_ok : map.ok mem32 := SortedListWord.ok 32 byte.
Local Instance localsL32 : map.map Z (bits 32) := SortedListZ.map (bits 32).
Local Instance localsL32_ok : map.ok localsL32 := SortedListZ.ok _.
Local Instance localsH32: map.map string (bits 32) := SortedListString.map (bits 32).
Local Instance localsH32_ok : map.ok localsH32 := SortedListString.ok _.
Local Instance RV32I_bitwidth: FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.

Lemma compile_fs_total : compile compile_ext_call fs_total = RES.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions compile_fs_total.

Lemma valid_fs_total : valid_src_funs fs_total = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions valid_fs_total.
