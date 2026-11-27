(** Jalon 3 : compilation des opérations du corps GF(2^255-19) (fiat-crypto, bedrock2) vers RV32IM par le compilateur prouvé
    de bedrock2, et mesure de la taille du code. *)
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
Require Crypto.Bedrock.End2End.X25519.Field25519.
Require Crypto.Bedrock.Group.AdditionChains.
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

Import Crypto.Bedrock.End2End.X25519.Field25519.
Local Existing Instance Field25519.field_parameters.
Definition fe25519_inv := AdditionChains.fe25519_inv (field_parameters:=Field25519.field_parameters).

Definition fs_field :=
  &[,fe25519_mul; fe25519_square; fe25519_add; fe25519_sub; fe25519_carry_add; fe25519_carry_sub;
     fe25519_from_bytes; fe25519_to_bytes; fe25519_inv].

Definition instrs_field :=
  match (compile compile_ext_call fs_field) with Success (instrs, _, _) => instrs | _ => nil end.
Definition finfo_field :=
  match (compile compile_ext_call fs_field) with Success (_, finfo, _) => finfo | _ => nil end.
Definition req_stack_field :=
  match (compile compile_ext_call fs_field) with Success (_, _, r) => r | _ => 0 end.

(** Nombre d'instructions (4 octets chacune) et occupation de pile requise (en mots). *)
Eval vm_compute in (List.length instrs_field).
Eval vm_compute in req_stack_field.
Eval vm_compute in finfo_field.

(** Image binaire (mots de 32 bits) et table des fonctions, pour tools/field/run-tests.sh. *)
Redirect "field25519-code" Eval vm_compute in (List.map (fun i => Encode.encode i) instrs_field).
Redirect "field25519-finfo" Eval vm_compute in finfo_field.
