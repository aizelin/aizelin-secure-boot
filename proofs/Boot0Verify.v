(** Jalon 6a (ii) (4b), pièce 2 : instanciation de [compiler_correct_wp] (Pipeline.v l.764) sur la table complète [fs_total]
    (image RV32IM [Ed25519J5Size.instrs_of], table [finfo], pile [stack_words]) pour la fonction ["ed25519_verify"] : [verify_run].
    Les conditions de compilation sont prouvées sans recalcul : [compile_fs_total_eq] (de [Boot0VerifyComp.v]), [valid_fs_total],
    [nodup_fs_total], [verify_pos_ok] (adresse relative de la fonction dans [finfo]). Restent à la charge de l'appelant : l'appel
    de haut niveau [MetricLeakageSemantics.call ...] (venant de [ed25519_verify_closed] par [metricleakage_to_plain_call]) et les
    hypothèses de machine ([machine_ok], arguments, pile). Aucun axiome hors ceux hérités de riscv-coq (funext, propext), aucun [Admitted] (instance [PR] : [Boot0PR.Boot0PR_Prims]). *)
From Stdlib Require Import ZArith List String Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline compiler.util.Common.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimal.
Require Import compiler.MMIO bedrock2.FE310CSemantics.
Require compiler.FlatToRiscvCommon.
Require Import bedrock2.SemanticsRelations.
From AizelinSBProofs Require Import Ed25519Table Ed25519J5Size Boot0Isa Boot0Metric Boot0VerifyComp Boot0PR.
Import riscv.Platform.RiscvMachine.
Open Scope Z_scope. Open Scope string_scope.
#[local] Existing Instances Boot0Isa.mem32 Boot0Isa.mem32_ok Boot0Isa.regs32 Boot0Isa.regs32_ok Boot0Isa.RV32I_bitwidth.
#[local] Existing Instance riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage.
#[local] Existing Instance riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams.
#[local] Existing Instance coqutil.Map.SortedListString.map.
#[local] Existing Instance coqutil.Map.SortedListString.ok.

(** Adresse relative de ["ed25519_verify"] dans l'image : lue dans [finfo] par calcul. *)
Definition verify_pos : Z :=
  match map.get (map.of_list finfo) "ed25519_verify" with Some z => z | None => 0 end.
Lemma verify_pos_ok : map.get (map.of_list finfo) "ed25519_verify" = Some verify_pos.
Proof. vm_compute. reflexivity. Qed.

(** Les noms de la table sont deux à deux distincts. *)
Fixpoint nodupb (l : list string) : bool :=
  match l with nil => true | x :: l' => andb (negb (existsb (String.eqb x) l')) (nodupb l') end.
Lemma nodupb_sound l : nodupb l = true -> NoDup l.
Proof.
  induction l as [|x l IH]; cbn; intros H; [constructor|].
  apply Bool.andb_true_iff in H as [H1 H2]. constructor; [|exact (IH H2)].
  intros Hin. apply Bool.negb_true_iff in H1. apply Bool.not_true_iff_false in H1. apply H1.
  apply existsb_exists. exists x. split; [exact Hin | apply String.eqb_refl].
Qed.
Lemma nodup_fs_total : NoDup (map fst fs_total).
Proof. apply nodupb_sound. vm_compute. reflexivity. Qed.

(** [compile] sur la table vaut [Success] de l'image figée. *)
Lemma compile_fs_total_eq : compile compile_ext_call fs_total = Success (instrs_of, finfo, stack_words).
Proof. refine (eq_trans compile_fs_total _). reflexivity. Qed.

(** Spécification externe vide : [verify] n'appelle aucun [interact] (le source est sans [interact], cf. [LeakToPlain.nsfree]).
    On instancie donc [compiler_correct_wp] sur la monade [OState MRM] de [MetricMinimal] (celle de [runsTo_steps]) et non sur
    la monade libre de [MetricMinimalMMIO] : l'obligation [compile_ext_call_correct] est vide, car [FlatImp.exec] d'un
    [SInteract] exige [ext_spec] (fausse ici). *)
Definition ext0 : @LeakageSemantics.ExtSpec 32 _ Boot0Isa.mem32 := fun _ _ _ _ _ => False.
Lemma ext0_ok : LeakageSemantics.ext_spec.ok ext0.
Proof.
  split.
  - intros; exfalso; unfold ext0 in *; contradiction.
  - intros t mGive act args post1 post2 H Hx; unfold ext0 in *; exact Hx.
  - intros; unfold ext0 in *; assumption.
Qed.

Lemma compile_ext_call_correct0 : forall resvars extcall argvars,
  @FlatToRiscvCommon.compiles_FlatToRiscv_correctly RV32IM 32 _ Boot0Isa.regs32 _ compile_ext_call leak_ext_call Boot0Isa.mem32 _ (OState MRM) _ _ _ ext0 _ compile_ext_call
    (FlatImp.SInteract resvars extcall argvars).
Proof.
  intros resvars extcall argvars. unfold FlatToRiscvCommon.compiles_FlatToRiscv_correctly.
  intros e pick ik it imH irH imc post Hexec. exfalso. inversion Hexec; subst.
  unfold ext0 in *; contradiction.
Qed.

(** [compiler_correct_wp] instancié sur [fs_total] et ["ed25519_verify"] (monade [OState MRM], machine [MetricMinimal]). *)
Definition verify_run_gen :=
  @compiler_correct_wp 32 _ Boot0Isa.mem32 _ ext0 _ _ ext0_ok Boot0Isa.regs32 (OState MRM) _
    (riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage) (riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams)
    Boot0Isa.regs32_ok Boot0PR.Boot0PR_Prims RV32IM _
    compile_ext_call leak_ext_call compile_ext_call_correct0 ltac:(reflexivity) fs_total instrs_of finfo stack_words "ed25519_verify".

Definition verify_run p_funcs stack_hi ret_addr kH kL :=
  verify_run_gen p_funcs stack_hi ret_addr verify_pos valid_fs_total compile_fs_total_eq kH kL.

Print Assumptions nodup_fs_total.
Print Assumptions compile_fs_total_eq.
Print Assumptions verify_pos_ok.
Set Printing Width 200.
Check verify_run.
