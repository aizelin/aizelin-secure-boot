(** Jalon 1 (AEAD) : compilation de ChaCha20-Poly1305 (aead_seal, aead_open et leurs sous-fonctions, bloc ChaCha20 de fiat, Poly1305) vers RV32IM, de bedrock2, et mesure de la taille du code. *)
Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import compiler.util.Common.
Require Import riscv.Platform.MinimalLogging bedrock2.MetricLogging riscv.Platform.MetricMinimal.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList coqutil.Tactics.fwd.
Require Import compiler.MemoryLayout compiler.StringNameGen riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
From AizelinSBProofs Require Import Field1305Gen Poly1305Code AeadCode AeadMac AeadLens AeadEnc AeadSeal AeadCmp AeadOpen.
From AizelinSBProofs Require ChaChaCtr.
Require Import Crypto.Bedrock.Specs.Field.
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

Local Existing Instance Field1305Gen.field_parameters.

Definition fs_aead : list (string * Syntax.func) :=
  [("chacha20_block", ChaChaCtr.chacha20_block); ("quarter", ChaChaCtr.quarter);
   zero17; load_block; step; clamp; blocks; finish; xor_fn; encrypt_fn; updpad_fn; lens_fn; seal_fn; ctcmp_fn; open_fn;
   ("fe1305_mul", fe1305_mul); ("fe1305_carry_add", fe1305_carry_add); ("fe1305_from_bytes", fe1305_from_bytes); ("fe1305_to_bytes", fe1305_to_bytes)].

Definition instrs_aead :=
  match (compile compile_ext_call fs_aead) with Success (instrs, _, _) => instrs | _ => nil end.
Definition finfo_aead :=
  match (compile compile_ext_call fs_aead) with Success (_, finfo, _) => finfo | _ => nil end.
Definition req_stack_aead :=
  match (compile compile_ext_call fs_aead) with Success (_, _, r) => r | _ => 0 end.

Eval vm_compute in (List.length instrs_aead).
Eval vm_compute in req_stack_aead.
Eval vm_compute in finfo_aead.

(** Image et table des fonctions, rejouees par tools/aead/run-tests.sh sur l'interpreteur RV32IM. *)
Redirect "aead-code" Eval vm_compute in (List.map (fun i => Encode.encode i) instrs_aead).
Redirect "aead-finfo" Eval vm_compute in finfo_aead.
