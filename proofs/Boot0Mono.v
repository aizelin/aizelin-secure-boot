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
Require Import coqutil.Word.Bitwidth coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties.
Require coqutil.Map.Memory.
Require Import riscv.Spec.Primitives.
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

Section StoreMem.
  Context {width: Z} {BW: Bitwidth width} {mem: map.map (bits width) byte} {memok: map.ok mem}.

  Lemma of_Z_S (i : nat) : bits.of_Z width (Z.of_nat (S i)) = Zmod.add 1 (bits.of_Z width (Z.of_nat i)).
  Proof. rewrite Nat2Z.inj_succ, <- Z.add_1_l, Zmod.of_Z_add. reflexivity. Qed.

  Lemma of_Z_0 : bits.of_Z width (Z.of_nat 0) = 0%Zmod.
  Proof. reflexivity. Qed.

  Lemma invalidate_In n : forall (a b : bits width) xa,
      In b (invalidateWrittenXAddrs n a xa) ->
      In b xa /\ forall i, (i < n)%nat -> b <> Zmod.add a (bits.of_Z width (Z.of_nat i)).
  Proof.
    induction n as [|n IH]; intros a b xa H; cbn in H.
    - split; [exact H | intros; lia].
    - unfold removeXAddr in H. apply filter_In in H as [H1 H2].
      destruct (IH _ _ _ H1) as [Hx Hi]. split; [exact Hx|].
      intros i Hi'. destruct i as [|i].
      + intros Hb. rewrite of_Z_0 in Hb.
        assert (E : Zmod.add a 0%Zmod = a) by apply Zmod.add_0_r. rewrite E in Hb. subst b.
        pose proof (Zmod.eqb_spec a a) as Hs.
        inversion Hs as [Heq Hb' | Hne Hb']; rewrite <- Hb' in H2; cbn in H2;
          [discriminate | exfalso; apply Hne; reflexivity].
      + intros Hb. apply (Hi i); [lia|].
        rewrite Hb, of_Z_S, Zmod.add_assoc. reflexivity.
  Qed.

  Add Ring __wring: (Zmod.ring_theory (2 ^ width)).

  Lemma store_bytes_other n (m m' : mem) (a b : bits width) (v : bits (8 * Z.of_nat n)) :
    riscv.Platform.Memory.store_bytes n m a v = Some m' ->
    (forall i, (i < n)%nat -> b <> Zmod.add a (bits.of_Z width (Z.of_nat i))) ->
    map.get m' b = map.get m b.
  Proof.
    intros H Hi. unfold riscv.Platform.Memory.store_bytes, coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes in H.
    destruct (coqutil.Map.Memory.load_bytes m a (length (le_split n (Zmod.unsigned v)))) as [bs|] eqn:E; [|discriminate].
    inversion H; subst m'; clear H. unfold coqutil.Map.Memory.unchecked_store_bytes.
    assert (Ex : map.get (map.of_list_word_at a (le_split n (Zmod.unsigned v))) b = None).
    { rewrite (map.get_of_list_word_at width_pos). apply nth_error_None. rewrite length_le_split.
      destruct (Nat.le_gt_cases n (Z.to_nat (Zmod.unsigned (Zmod.sub b a)))) as [Hle|Hlt]; [exact Hle|exfalso].
      apply (Hi _ Hlt).
      rewrite Znat.Z2Nat.id by (pose proof (bits.unsigned_range (Zmod.sub b a) width_nonneg); lia).
      rewrite Zmod.of_Z_unsigned. ring. }
    rewrite map.get_putmany_dec.
    match goal with |- context [match ?x with _ => _ end] =>
      let Hx := fresh "Hx" in assert (Hx : x = None) by exact Ex; rewrite Hx; reflexivity end.
  Qed.

  (** Ce que [storeN] garantit : un octet encore exécutable après l'écriture l'était avant, et n'a pas changé. *)
  Lemma store_bytes_inv n (m m' : mem) (a b : bits width) (v : bits (8 * Z.of_nat n)) xa :
    riscv.Platform.Memory.store_bytes n m a v = Some m' ->
    In b (invalidateWrittenXAddrs n a xa) -> In b xa /\ map.get m' b = map.get m b.
  Proof.
    intros H Hb. destruct (invalidate_In _ _ _ _ Hb) as [Hx Hi]. split; [exact Hx|].
    exact (store_bytes_other _ _ _ _ _ _ H Hi).
  Qed.
End StoreMem.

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

Lemma Good_loadByte k a : Good (@Spec.Machine.loadByte (OState RM) (bits 32) _ _ _ k a).
Proof. gprim. Qed.
Lemma Good_loadHalf k a : Good (@Spec.Machine.loadHalf (OState RM) (bits 32) _ _ _ k a).
Proof. gprim. Qed.
Lemma Good_loadWord k a : Good (@Spec.Machine.loadWord (OState RM) (bits 32) _ _ _ k a).
Proof. gprim. Qed.
Lemma Good_loadDouble k a : Good (@Spec.Machine.loadDouble (OState RM) (bits 32) _ _ _ k a).
Proof. gprim. Qed.
Lemma Good_setCSRField f v : Good (@Spec.Machine.setCSRField (OState RM) (bits 32) _ _ _ f v).
Proof. gprim. Qed.
Lemma Good_setPrivMode v : Good (@Spec.Machine.setPrivMode (OState RM) (bits 32) _ _ _ v).
Proof. gprim. Qed.
Lemma Good_fence a b : Good (@Spec.Machine.fence (OState RM) (bits 32) _ _ _ a b).
Proof. gprim. Qed.
Lemma Good_makeReservation a : Good (@Spec.Machine.makeReservation (OState RM) (bits 32) _ _ _ a).
Proof. gprim. Qed.
Lemma Good_clearReservation a : Good (@Spec.Machine.clearReservation (OState RM) (bits 32) _ _ _ a).
Proof. gprim. Qed.
Lemma Good_checkReservation a : Good (@Spec.Machine.checkReservation (OState RM) (bits 32) _ _ _ a).
Proof. gprim. Qed.
Lemma Good_endCycleEarly A : Good (@Spec.Machine.endCycleEarly (OState RM) (bits 32) _ _ _ A).
Proof. gprim. Qed.
Lemma Good_leakEvent e : Good (leakEvent e : OState RM unit).
Proof. gprim. Qed.

Lemma Good_storeN n kind a v : Good (@riscv.Platform.Minimal.storeN 32 _ mem32 regs32 n kind a v).
Proof.
  intros m r m' H. destruct m as [regs pc npc mem xa log tr].
  gnorm H. cbv [riscv.Platform.Minimal.fail_if_None] in H.
  destruct (riscv.Platform.Memory.store_bytes n mem a v) as [mem1|] eqn:E; gnorm H; inversion H; subst.
  - split; cbn; intros b Hb; [ exact (proj1 (store_bytes_inv _ _ _ _ _ _ _ E Hb)) | exact (proj2 (store_bytes_inv _ _ _ _ _ _ _ E Hb)) ].
  - apply Mono_refl.
Qed.
Lemma Good_storeByte k a v : Good (@Spec.Machine.storeByte (OState RM) (bits 32) _ _ _ k a v).
Proof. exact (Good_storeN 1 k a v). Qed.
Lemma Good_storeHalf k a v : Good (@Spec.Machine.storeHalf (OState RM) (bits 32) _ _ _ k a v).
Proof. exact (Good_storeN 2 k a v). Qed.
(** [storeWord] de [MinimalLogging] : consigne le rangement dans [getLog], puis [storeN 4]. *)
Lemma Good_storeWord k a v : Good (@Spec.Machine.storeWord (OState RM) (bits 32) _ _ _ k a v).
Proof.
  intros m r m' H. destruct m as [regs pc npc mem xa log tr].
  gnorm H. cbv [riscv.Platform.Minimal.fail_if_None] in H.
  destruct (riscv.Platform.Memory.store_bytes 4 mem a v) as [mem1|] eqn:E; gnorm H; inversion H; subst.
  - split; cbn; intros b Hb; [ exact (proj1 (store_bytes_inv _ _ _ _ _ _ _ E Hb)) | exact (proj2 (store_bytes_inv _ _ _ _ _ _ _ E Hb)) ].
  - apply Mono_fields; reflexivity.
Qed.
Lemma Good_storeDouble k a v : Good (@Spec.Machine.storeDouble (OState RM) (bits 32) _ _ _ k a v).
Proof. exact (Good_storeN 8 k a v). Qed.

Lemma Good_translate a b c : Good (@Spec.Machine.translate (OState RM) (bits 32) _ _ _ _ a b c).
Proof. gprim. Qed.
Lemma Good_flushTLB : Good (@Spec.Machine.flushTLB (OState RM) (bits 32) _ _ _ _).
Proof. gprim. Qed.

(** Reste à faire (voir la note de reprise de §10) : [Good] pour [loadN], [storeN] (avec [StoreMem]), [setCSRField], [setPrivMode],
    [fence], [makeReservation] & co, [leakEvent] ; la clôture sur [execute] / [leakage_of_instr] (cas par cas sur l'instruction,
    tactique « [Good_Bind_fail] si la première primitive est [fail_hard], sinon [Good_Bind] », dépliage de [raiseException],
    [CSRGetSet.getCSR]/[setCSR], [translate] = [Return]) ; [StoreMem] ; la relation [getNextPc = getPc + 4] après un pas.
    [gprim] passe sur [getRegister], [setRegister] (le champ [mem]/[xaddrs] d'un état variable ne se lit qu'après [destruct]). *)
Print Assumptions Good_Bind.
Print Assumptions Good_endCycleNormal.
