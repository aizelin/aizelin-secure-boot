(** Jalon 4 : une seule table de fonctions bedrock2 — SHA-512 (jalon 2), corps (jalon 3, fiat-crypto), points, décodage et
    scalaires (jalon 4) — compilée vers RV32IM par le compilateur prouvé de bedrock2 ; mesure de la taille du code.
    Ce fichier ne se compile que si les preuves de SHA-512 et celles de fiat-crypto partagent un même arbre bedrock2. *)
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
From AizelinSB Require Import Sha512Code Ed25519Code Sc25519Code.
From AizelinSBProofs Require Ed25519Point Ed25519Fe Ed25519Pow.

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
Local Existing Instance Field25519.frep25519.
Definition fe25519_inv := AdditionChains.fe25519_inv (field_parameters:=Field25519.field_parameters).

Definition fs_sha512 := &[,add64; bsig0; bsig1; ssig0; ssig1; be32; put_be32; blk_step; sched_step; round_step;
  copy_step; fold_step; compress; pad_step; copy_out; sha512].

Definition fs_field :=
  &[,fe25519_mul; fe25519_square; fe25519_add; fe25519_sub; fe25519_carry_add; fe25519_carry_sub;
     fe25519_from_bytes; fe25519_to_bytes; fe25519_copy; fe25519_from_word; fe25519_inv].

Definition fs_derived : list (string * Syntax.func) :=
  [ ("ge_add", Ed25519Point.ge_add_body); ("ge_dbl", Ed25519Point.ge_dbl_body); ("ge_cache", Ed25519Point.ge_cache_body);
    ("ge_copy", Ed25519Point.ge_copy_body); ("ge_zero", Ed25519Point.ge_zero_body);
    ("fe_x2pre", Ed25519Fe.fe_x2pre_body); ("fe_sq", Ed25519Fe.fe_sq_body); ("fe_mul2", Ed25519Fe.fe_mul2_body);
    ("fe_neg", Ed25519Fe.fe_neg_body); ("fe_copy1", Ed25519Fe.fe_copy1_body); ("fe_const0", Ed25519Fe.fe_const0_body);
    ("fe_const1", Ed25519Fe.fe_const1_body); ("fe25519_pow22523", Ed25519Pow.fe25519_pow22523) ].

Definition fs_j4 := &[,ge_smul_step; ge_smul; ge_decode_y; ge_recover_x; ge_decode; sc_sub_limb; sc_step; sc_reduce; bytes_eq].

Definition fs_all := (fs_sha512 ++ fs_field ++ fs_derived ++ fs_j4)%list.
Definition fs_ed := (fs_field ++ fs_derived ++ fs_j4)%list.

Definition instrs_of fs := match (compile compile_ext_call fs) with Success (instrs, _, _) => instrs | _ => nil end.
Definition finfo_of fs := match (compile compile_ext_call fs) with Success (_, finfo, _) => finfo | _ => nil end.
Definition stack_of fs := match (compile compile_ext_call fs) with Success (_, _, r) => r | _ => 0 end.

(** Toute la table (SHA-512, corps, jalon 4) : nombre d'instructions (4 octets chacune) et pile requise (mots). *)
Eval vm_compute in (List.length (instrs_of fs_all), stack_of fs_all).
(** Corps et jalon 4 seuls. *)
Eval vm_compute in (List.length (instrs_of fs_ed), stack_of fs_ed).
(** Jalon 4 seul (points, décodage, scalaires, sans les fonctions de fiat-crypto) : par différence avec la table précédente. *)
Eval vm_compute in (List.length (instrs_of fs_field)).
Eval vm_compute in finfo_of fs_all.

(** Image binaire et table des fonctions, pour tools/ed25519/run-tests.sh. *)
Redirect "ed25519-j4-code" Eval vm_compute in (List.map (fun i => Encode.encode i) (instrs_of fs_all)).
Redirect "ed25519-j4-finfo" Eval vm_compute in finfo_of fs_all.
