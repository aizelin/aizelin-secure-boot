(** Jalon 5 : la table complète de [ed25519_verify] ([fs_total] d'[Ed25519Table.v] : 57 fonctions bedrock2 — SHA-512, corps de
    fiat-crypto, dérivés de Rupicola, jalons 4 et 5) compilée vers RV32IM par le compilateur prouvé de bedrock2 ; mesure de la
    taille du code (instructions, octets, par fonction) et de la pile (mots).
    Ce fichier calque [Ed25519J4Size.v] (qui garde sa propre table : le jalon 4 reste reproductible) mais importe [fs_total].
    La compilation n'est faite qu'une fois ([RES], évalué par [vm_compute]) ; la pile par fonction est calculée sur le
    programme plat obtenu après les phases du compilateur (aplatissement, immédiats, code mort, allocation de registres,
    débordement), avec [FitsStack.stack_usage_of_fun], c'est-à-dire la fonction même qui fournit la pile du compilateur. *)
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
Require Import compiler.Spilling compiler.RegAlloc compiler.DeadCodeElimDef compiler.UseImmediateDef compiler.FlattenExprDef compiler.FitsStack.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
Require Crypto.Bedrock.End2End.X25519.Field25519.
Require Crypto.Bedrock.Group.AdditionChains.
Require Import Crypto.Bedrock.Specs.Field.
From AizelinSB Require Import Sha512Code Ed25519Code Sc25519Code Verify5Code.
From AizelinSBProofs Require Import Ed25519Table.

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

(** Une seule compilation de toute la table (environ 2 minutes), figée en terme clos. *)
Definition RES := ltac:(let r := eval vm_compute in (compile compile_ext_call fs_total) in exact r).

Definition instrs_of := match RES with Success (instrs, _, _) => instrs | _ => nil end.
Definition finfo := match RES with Success (_, fi, _) => fi | _ => nil end.
Definition stack_words := match RES with Success (_, _, r) => r | _ => -1 end.
Definition n_instrs : nat := List.length instrs_of.

(** Sortie du compilateur : [true] si la compilation a réussi. *)
Eval vm_compute in (match RES with Success _ => true | _ => false end).
(** Nombre d'instructions (4 octets chacune) et pile requise (mots) de toute la table. *)
Eval vm_compute in (n_instrs, stack_words).
(** Octets de code. *)
Eval vm_compute in (4 * n_instrs)%nat.

(** Taille par fonction : l'adresse de début (en octets) de chaque fonction est dans [finfo] ; une fonction occupe l'espace
    jusqu'au début de la suivante dans l'image (ou jusqu'à la fin de l'image). *)
Definition total_bytes : Z := 4 * Z.of_nat n_instrs.
Definition next_off (o : Z) : Z :=
  List.fold_left (fun m '(_, o') => if andb (Z.ltb o o') (Z.ltb o' m) then o' else m) finfo total_bytes.
Definition sizes : list (string * Z) :=
  List.map (fun '(n, o) => (n, (next_off o - o) / 4)) finfo.

(** (nom, instructions) par fonction. *)
Eval vm_compute in sizes.
(** Contrôle : la somme des tailles par fonction égale le total. *)
Eval vm_compute in (List.fold_right (fun '(_, s) a => s + a) 0 sizes = Z.of_nat n_instrs).

(** Groupes : SHA-512 (16 fonctions), corps de fiat-crypto (11), dérivés (13), jalon 4 (9), jalon 5 (8). *)
Definition size_of_group (g : list (string * Syntax.func)) : Z :=
  List.fold_left (fun a '(n, _) => a + match List.find (fun '(m, _) => String.eqb m n) sizes with Some (_, s) => s | None => 0 end) g 0.
Eval vm_compute in (size_of_group fs_sha512, size_of_group fs_field, size_of_group fs_derived, size_of_group fs_j4, size_of_group fs_j5).

(** Pile par fonction (mots), sur le programme plat après les phases du compilateur. Les fonctions du programme sont
    appelées par leur nom ; [stack_usage_of_fun] exige un point d'entrée sans argument, on lui donne donc un appel sans liaisons. *)
Definition flat_env :=
  (compose_phases flatten_functions
  (compose_phases (useimmediate_functions is5BitImmediate is12BitImmediate)
  (compose_phases dce_functions
  (compose_phases regalloc_functions
                  spill_functions)))) (map.of_list fs_total).

Definition stack_of_fun (fn : string) : Z :=
  match flat_env with
  | Success e => match FitsStack.stack_usage_of_fun e fn with Success z => z | _ => -1 end
  | _ => -2
  end.

Definition STK : list (string * Z) :=
  ltac:(let r := eval vm_compute in (List.map (fun nf => (fst nf, stack_of_fun (fst nf))) fs_total) in exact r).
Eval vm_compute in STK.

(** Image binaire et table des fonctions, pour tools/ed25519/run-tests-j5.sh. *)
Redirect "ed25519-j5-code" Eval vm_compute in (List.map (fun i => Encode.encode i) instrs_of).
Redirect "ed25519-j5-finfo" Eval vm_compute in finfo.
Redirect "ed25519-j5-sizes" Eval vm_compute in sizes.
Redirect "ed25519-j5-stack" Eval vm_compute in STK.
