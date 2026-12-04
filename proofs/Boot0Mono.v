(** Jalon 6a (ii), lemme générique du modèle : « un pas ne fait que retirer des xaddrs et ne change que les octets qu'il retire ».
    Cadre : [Mono m m'] (les xaddrs de [m'] sont ceux de [m] moins des retraits ; un octet exécutable de [m'] a la même valeur
    dans [m]) et [Good c] (toute exécution de la computation [c] de la monade [OState RM] vérifie [Mono]). [Good] est stable
    par [Bind]/[Return] ; chaque primitive de [riscv.Platform.Minimal] est [Good] ; seul [storeN] écrit, il retire les xaddrs
    qu'il écrit ([StoreMem], propriété pure de [Memory.store_bytes] et [invalidateWrittenXAddrs]).
    Aucun axiome, aucun [Admitted] : ce qui n'est pas prouvé est une hypothèse explicite de la section ([StoreMem]). *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require compiler.FlatToRiscvCommon.
From AizelinSBProofs Require Import Boot0Isa.
Import riscv.Platform.RiscvMachine.
#[local] Existing Instances Boot0Isa.mem32 Boot0Isa.mem32_ok Boot0Isa.regs32 Boot0Isa.regs32_ok Boot0Isa.RV32I_bitwidth.
Open Scope Z_scope.

Definition Mono (m m' : RM) : Prop :=
  (forall a, In a (getXAddrs m') -> In a (getXAddrs m)) /\
  (forall a, In a (getXAddrs m') -> map.get (getMem m') a = map.get (getMem m) a).

Lemma Mono_refl m : Mono m m.
Proof. split; auto. Qed.

Lemma Mono_trans m1 m2 m3 : Mono m1 m2 -> Mono m2 m3 -> Mono m1 m3.
Proof.
  intros [A1 B1] [A2 B2]; split; intros a Ha.
  - apply A1, A2, Ha.
  - rewrite (B2 a Ha). apply B1, A2, Ha.
Qed.

(** Un champ de la machine autre que [mem] et [xaddrs] change : [Mono]. *)
Lemma Mono_fields m m' : getMem m' = getMem m -> getXAddrs m' = getXAddrs m -> Mono m m'.
Proof. intros H1 H2. split; intros a Ha; [rewrite H2 in Ha | rewrite H1]; auto. Qed.

Definition Good {A} (c : OState RM A) : Prop := forall m r m', c m = (r, m') -> Mono m m'.

Lemma Good_Return {A} (a : A) : Good (Return a).
Proof. intros m r m' H. cbn in H. inversion H; subst. apply Mono_refl. Qed.

Lemma Good_Bind {A B} (c : OState RM A) (f : A -> OState RM B) :
  Good c -> (forall a, Good (f a)) -> Good (Bind c f).
Proof.
  intros Hc Hf m r m' H. cbn in H.
  destruct (c m) as [ [a|] m1 ] eqn:E.
  - eapply Mono_trans; [exact (Hc _ _ _ E) | exact (Hf a _ _ _ H)].
  - inversion H; subst. exact (Hc _ _ _ E).
Qed.

(** Une computation qui échoue d'emblée sans toucher l'état ([fail_hard]) : la suite est sans importance. *)
Lemma Good_Bind_fail {A B} (c : OState RM A) (f : A -> OState RM B) :
  (forall m, c m = (None, m)) -> Good (Bind c f).
Proof.
  intros Hc m r m' H. cbn in H. rewrite (Hc m) in H. inversion H; subst. apply Mono_refl.
Qed.

(** * Primitives de [Minimal] *)
Ltac gnorm H := cbn in H; cbv [OStateOperations.put OStateOperations.get OStateOperations.fail_hard] in H; cbn in H.
Ltac gprim_rec H :=
  first [ match type of H with context [match ?x with _ => _ end] =>
            let E := fresh "E" in destruct x eqn:E; gnorm H; gprim_rec H end
        | (inversion H; subst; first [apply Mono_refl | (match goal with mm : RM |- _ => destruct mm end; apply Mono_fields; reflexivity)]) ].
Ltac gprim := intros m ? ? H; gnorm H; gprim_rec H.

Lemma Good_getRegister r : Good (@Spec.Machine.getRegister (OState RM) (bits 32) _ _ _ r).
Proof. gprim. Qed.
Lemma Good_setRegister r v : Good (@Spec.Machine.setRegister (OState RM) (bits 32) _ _ _ r v).
Proof. gprim. Qed.
Lemma Good_getPC : Good (@Spec.Machine.getPC (OState RM) (bits 32) _ _ _).
Proof. gprim. Qed.
Lemma Good_setPC v : Good (@Spec.Machine.setPC (OState RM) (bits 32) _ _ _ v).
Proof. gprim. Qed.
Lemma Good_endCycleNormal : Good (@Spec.Machine.endCycleNormal (OState RM) (bits 32) _ _ _).
Proof. gprim. Qed.
Lemma Good_getCSRField f : Good (@Spec.Machine.getCSRField (OState RM) (bits 32) _ _ _ f).
Proof. gprim. Qed.
Lemma Good_getPrivMode : Good (@Spec.Machine.getPrivMode (OState RM) (bits 32) _ _ _).
Proof. gprim. Qed.

(** Reste à faire (voir la note de reprise de §10) : [Good] pour [loadN], [storeN] (avec [StoreMem]), [setCSRField], [setPrivMode],
    [fence], [makeReservation] & co, [leakEvent] ; la clôture sur [execute] / [leakage_of_instr] (cas par cas sur l'instruction,
    tactique « [Good_Bind_fail] si la première primitive est [fail_hard], sinon [Good_Bind] », dépliage de [raiseException],
    [CSRGetSet.getCSR]/[setCSR], [translate] = [Return]) ; [StoreMem] ; la relation [getNextPc = getPc + 4] après un pas.
    [gprim] passe sur [getRegister], [setRegister] (le champ [mem]/[xaddrs] d'un état variable ne se lit qu'après [destruct]). *)
Print Assumptions Good_Bind.
Print Assumptions Good_endCycleNormal.
