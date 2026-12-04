(** Jalon 6a (suite) : faits ISA de la garde de [boot0] sur le modèle riscv-coq ([riscv.Platform.Minimal], [Run.run1 RV32IM]).
    Trois pas : [addi t0, x0, 1] (indice 61), [bne a0, t0, 8] (62), puis [mret] (63, non exécuté ici) ou [jal x0, 0] (64, [spin]).
    Les lemmes [step_*] déroulent [Run.run1] pour un état [mkRiscvMachine regs pc npc mem xa log tr] dont le mot à [pc] est lisible
    et exécutable ([FetchAt]) ; seules la trace de fuite, les registres et [pc]/[nextPc] changent.
    [H_ok_isa], [H_bad_isa], [H_spin_isa] sont les trois hypothèses de [Boot0Safe.jump_safe] ; [jump_safe_isa] les instancie.
    Aucun axiome, aucun [Admitted]. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require compiler.FlatToRiscvCommon.
From AizelinSBProofs Require Boot0 BootPlan Boot0Safe.
Open Scope Z_scope.

Local Instance mem32 : map.map (bits 32) Init.Byte.byte := SortedListWord.map 32 byte.
Local Instance mem32_ok : map.ok mem32 := SortedListWord.ok 32 byte.
Local Instance regs32 : map.map Z (bits 32) := SortedListZ.map (bits 32).
Local Instance regs32_ok : map.ok regs32 := SortedListZ.ok _.
Local Instance RV32I_bitwidth: FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.

Definition RM : Type := @riscv.Platform.RiscvMachine.RiscvMachine 32 regs32 mem32 _.
Import riscv.Platform.RiscvMachine.

(** Un pas du modèle ; [None] = échec dur du modèle (exception, mémoire absente, adresse non exécutable). *)
Definition stepf (m : RM) : option RM :=
  match (Run.run1 RV32IM : OState RM unit) m with (Some _, m') => Some m' | (None, _) => None end.

Definition I_ (i : InstructionI) : Instruction := IInstruction i.
Definition C_ (i : InstructionCSR) : Instruction := CSRInstruction i.

(** Le mot à [pc] est lisible, exécutable, et se décode en [i]. *)
Definition FetchAt (mem : mem32) (xa : XAddrs) (pc : bits 32) (i : Instruction) : Prop :=
  isXAddr4B pc xa = true /\ exists z, Memory.load_Z mem pc 4 = Some z /\
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = i.

(** Déroulement de [run1] : on réécrit les lectures de registres au fur et à mesure que [cbn] expose l'état. *)
Ltac run1_prep Hd :=
  unfold stepf, Run.run1; cbn;
  match goal with
  | Hl : Memory.load_Z _ _ 4 = Some _, Hx : isXAddr4B _ _ = true |- _ => rewrite Hl; cbn; rewrite Hx; cbn
  end;
  match goal with |- context [decode RV32IM ?x] =>
    let HH := fresh "HH" in assert (HH : decode RV32IM x = _) by exact Hd; rewrite HH end;
  cbn.

Ltac rw_lookup r x H :=
  match goal with |- context [SortedList.lookup ?l r] =>
    let E := fresh "E" in assert (E : SortedList.lookup l r = Some x) by exact H; rewrite E end.


Ltac rw_lk :=
  match goal with
  | E : map.get _ ?r = Some ?v |- context [SortedList.lookup ?l ?r] =>
      let E' := fresh "E" in assert (E' : SortedList.lookup l r = Some v) by exact E; rewrite E'
  | E : map.get _ ?r = None |- context [SortedList.lookup ?l ?r] =>
      let E' := fresh "E" in assert (E' : SortedList.lookup l r = None) by exact E; rewrite E'
  end.

Ltac rw_eqb H :=
  match goal with |- context [Zmod.eqb ?a ?b] =>
    let E := fresh "Eb" in
    first [assert (E : Zmod.eqb a b = true) by exact H | assert (E : Zmod.eqb a b = false) by exact H]; rewrite E end.

Definition ov (o : option (bits 32)) : bits 32 := match o with Some v => v | None => Zmod.zero end.

Lemma step_addi regs pc npc (mem : mem32) xa log tr :
  FetchAt mem xa pc (I_ (Addi 5 0 1)) ->
  exists tr', stepf (mkRiscvMachine regs pc npc mem xa log tr) =
     Some (mkRiscvMachine (map.put regs 5 (Zmod.add (Zmod.of_Z _ 0) (Zmod.of_Z _ 1))) npc (Zmod.add npc 4) mem xa log tr').
Proof.
  intros (Hx & z & Hl & Hd). run1_prep Hd. eexists. reflexivity.
Qed.

(** [bne a0, t0, 8], registres égaux : pas de saut. *)
Lemma step_bne_eq regs pc npc (mem : mem32) xa log tr o10 o5 :
  FetchAt mem xa pc (I_ (Bne 10 5 8)) ->
  map.get regs 10 = o10 -> map.get regs 5 = o5 -> Zmod.eqb (ov o10) (ov o5) = true ->
  exists tr', stepf (mkRiscvMachine regs pc npc mem xa log tr) = Some (mkRiscvMachine regs npc (Zmod.add npc 4) mem xa log tr').
Proof.
  intros (Hx & z & Hl & Hd) H10 H5 Heq.
  destruct o10 as [v|]; destruct o5 as [w|]; cbn in Heq;
  run1_prep Hd;
  repeat first [rw_lk | rewrite Heq | progress cbn];
  eexists; reflexivity.
Qed.

(** Registres différents : saut de 8 (cible alignée : hypothèse [Hal]). *)
Lemma step_bne_ne regs pc npc (mem : mem32) xa log tr o10 o5 :
  FetchAt mem xa pc (I_ (Bne 10 5 8)) ->
  map.get regs 10 = o10 -> map.get regs 5 = o5 -> Zmod.eqb (ov o10) (ov o5) = false ->
  Zmod.eqb (Zmod.umod (Zmod.add pc 8) 4) (Zmod.of_Z _ 0) = true ->
  exists tr', stepf (mkRiscvMachine regs pc npc mem xa log tr) =
     Some (mkRiscvMachine regs (Zmod.add pc 8) (Zmod.add (Zmod.add pc 8) 4) mem xa log tr').
Proof.
  intros (Hx & z & Hl & Hd) H10 H5 Hne Hal.
  destruct o10 as [v|]; destruct o5 as [w|]; cbn in Hne;
  run1_prep Hd;
  repeat first [rw_lk | rewrite Hne | rw_eqb Hal | progress cbn];
  eexists; reflexivity.
Qed.

(** [jal x0, 0] : saute sur place (cible alignée : hypothèse). *)
Lemma step_jal_self regs pc npc (mem : mem32) xa log tr :
  FetchAt mem xa pc (I_ (Jal 0 0)) ->
  Zmod.eqb (Zmod.umod (Zmod.add pc (Zmod.of_Z _ 0)) 4) (Zmod.of_Z _ 0) = true ->
  exists tr', stepf (mkRiscvMachine regs pc npc mem xa log tr) =
     Some (mkRiscvMachine regs (Zmod.add pc (Zmod.of_Z _ 0)) (Zmod.add (Zmod.add pc (Zmod.of_Z _ 0)) 4) mem xa log tr').
Proof.
  intros (Hx & z & Hl & Hd) Hal.
  run1_prep Hd.
  repeat first [rw_eqb Hal | progress cbn].
  eexists. reflexivity.
Qed.

(** [mret] : bloqué dans [Minimal] ([getPrivMode := fail_hard]) : le pas échoue, quel que soit l'état. *)
Lemma step_mret_stuck regs pc npc (mem : mem32) xa log tr :
  FetchAt mem xa pc (C_ Mret) ->
  stepf (mkRiscvMachine regs pc npc mem xa log tr) = None.
Proof.
  intros (Hx & z & Hl & Hd). run1_prep Hd. reflexivity.
Qed.

(** * Niveau [Z] : états de [boot0] *)
Definition addr_of := Boot0.addr_of.
Definition A (i : Z) : bits 32 := bits.of_Z 32 (addr_of i).
Definition pcZ (m : RM) : Z := Zmod.unsigned (getPc m).
Definition a0Z (m : RM) : Z := match map.get (getRegs m) 10 with Some v => Zmod.unsigned v | None => 0 end.
Definition FetchI (m : RM) (i : Z) (ins : Instruction) : Prop := FetchAt (getMem m) (getXAddrs m) (A i) ins.

(** Invariant : [nextPc = pc + 4] (vrai après tout pas) et les mots des indices 61 à 64 sont lisibles, exécutables et décodent
    [addi t0,x0,1], [bne a0,t0,8], [mret], [jal x0,0] ; le [mret] (63) n'est jamais exécuté avec succès dans [Minimal]
    ([step_mret_stuck] : le pas échoue) ; son mot figure dans [Inv] pour que cet échec soit établi. *)
Definition Inv (m : RM) : Prop :=
  getNextPc m = Zmod.add (getPc m) 4 /\
  FetchI m 61 (I_ (Addi 5 0 1)) /\ FetchI m 62 (I_ (Bne 10 5 8)) /\ FetchI m 63 (C_ Mret) /\ FetchI m 64 (I_ (Jal 0 0)).

Lemma A_succ i : Zmod.add (A i) 4 = A (i + 1).
Proof.
  assert (E : addr_of (i + 1) = addr_of i + 4) by (unfold addr_of, Boot0.addr_of; lia).
  unfold A. rewrite E, Zmod.of_Z_add. reflexivity.
Qed.

Lemma A_unsigned i : 0 <= i <= 100 -> Zmod.unsigned (A i) = addr_of i.
Proof.
  intros H. unfold A. rewrite Zmod.unsigned_of_Z_small; [reflexivity|].
  assert (Hb : Boot0.boot0_base = 63208) by (vm_compute; reflexivity).
  unfold addr_of, Boot0.addr_of. rewrite Hb. replace (2 ^ 32) with 4294967296 by reflexivity. lia.
Qed.

Definition v1 : bits 32 := Zmod.add (Zmod.of_Z (2 ^ 32) 0) (Zmod.of_Z (2 ^ 32) 1).
Lemma v1_unsigned : Zmod.unsigned v1 = 1.
Proof. vm_compute. reflexivity. Qed.
Lemma unsigned_is_v1 (v : bits 32) : Zmod.unsigned v = 1 -> v = v1.
Proof. intros H. apply Zmod.unsigned_inj. rewrite H, v1_unsigned. reflexivity. Qed.
Lemma pc_is_A (pc : bits 32) i : Zmod.unsigned pc = addr_of i -> pc = A i.
Proof. intros H. unfold A. rewrite <- (Zmod.of_Z_unsigned pc), H. reflexivity. Qed.
Lemma A_plus8 : Zmod.add (A 62) 8 = A 64.
Proof. vm_compute. reflexivity. Qed.
Lemma A_plus0 : Zmod.add (A 64) (Zmod.of_Z (2 ^ 32) 0) = A 64.
Proof. vm_compute. reflexivity. Qed.
Lemma A_unsigned_62 : Zmod.unsigned (A 62) = addr_of 62.
Proof. apply A_unsigned. lia. Qed.

Lemma H_ok_isa : forall s : RM, pcZ s = addr_of 61 -> Inv s -> a0Z s = 1 ->
  exists s1 s2, stepf s = Some s1 /\ pcZ s1 <> addr_of 63 /\ stepf s1 = Some s2 /\ pcZ s2 = addr_of 63 /\ a0Z s2 = 1.
Proof.
  intros [regs pc npc mem xa log tr] Hpc (Hn & F61 & F62 & F63 & F64) Ha.
  unfold pcZ, a0Z, FetchI in *. cbn [getMem getXAddrs getPc getNextPc getRegs] in *.
  apply pc_is_A in Hpc. subst pc.
  assert (Hnpc : npc = A 62) by (rewrite Hn, A_succ; reflexivity). subst npc.
  destruct (map.get regs 10) as [v10|] eqn:E10; [|lia].
  destruct (step_addi regs (A 61) (A 62) mem xa log tr F61) as [tr1 E1].
  assert (H10 : map.get (map.put regs 5 (Zmod.add (Zmod.of_Z (2 ^ 32) 0) (Zmod.of_Z (2 ^ 32) 1)) : regs32) 10 = Some v10)
    by (rewrite map.get_put_diff by lia; exact E10).
  assert (H5 : map.get (map.put regs 5 (Zmod.add (Zmod.of_Z (2 ^ 32) 0) (Zmod.of_Z (2 ^ 32) 1)) : regs32) 5 = Some v1)
    by (rewrite map.get_put_same; reflexivity).
  assert (Heq : Zmod.eqb (ov (Some v10)) (ov (Some v1)) = true)
    by (cbn; apply Zmod.eqb_eq; rewrite (unsigned_is_v1 v10 Ha); reflexivity).
  destruct (step_bne_eq _ (A 62) (Zmod.add (A 62) 4) mem xa log tr1 _ _ F62 H10 H5 Heq) as [tr2 E2].
  eexists; eexists. split; [exact E1|]. split.
  - unfold pcZ. cbn [getPc]. rewrite A_unsigned_62. unfold addr_of, Boot0.addr_of. lia.
  - split; [exact E2|]. split.
    + unfold pcZ. cbn [getPc]. rewrite A_succ, A_unsigned by lia. reflexivity.
    + unfold a0Z. cbn [getRegs]. rewrite H10. exact Ha.
Qed.

Lemma H_bad_isa : forall s : RM, pcZ s = addr_of 61 -> Inv s -> a0Z s <> 1 ->
  exists s1 s2, stepf s = Some s1 /\ pcZ s1 <> addr_of 63 /\ stepf s1 = Some s2 /\ pcZ s2 = addr_of 64 /\ Inv s2.
Proof.
  intros [regs pc npc mem xa log tr] Hpc (Hn & F61 & F62 & F63 & F64) Ha.
  unfold pcZ, a0Z, FetchI in *. cbn [getMem getXAddrs getPc getNextPc getRegs] in *.
  apply pc_is_A in Hpc. subst pc.
  assert (Hnpc : npc = A 62) by (rewrite Hn, A_succ; reflexivity). subst npc.
  destruct (step_addi regs (A 61) (A 62) mem xa log tr F61) as [tr1 E1].
  assert (Hne : Zmod.eqb (ov (map.get regs 10)) (ov (Some v1)) = false).
  { destruct (map.get regs 10) as [v10|] eqn:E10; cbn.
    - destruct (Zmod.eqb v10 v1) eqn:Eq.
      + exfalso. apply Zmod.eqb_eq in Eq. subst v10. apply Ha. rewrite v1_unsigned. reflexivity.
      + exact Eq.
    - vm_compute. reflexivity. }
  assert (H10 : map.get (map.put regs 5 (Zmod.add (Zmod.of_Z (2 ^ 32) 0) (Zmod.of_Z (2 ^ 32) 1)) : regs32) 10 = map.get regs 10)
    by (rewrite map.get_put_diff by lia; reflexivity).
  assert (H5 : map.get (map.put regs 5 (Zmod.add (Zmod.of_Z (2 ^ 32) 0) (Zmod.of_Z (2 ^ 32) 1)) : regs32) 5 = Some v1)
    by (rewrite map.get_put_same; reflexivity).
  assert (Hal : Zmod.eqb (Zmod.umod (Zmod.add (A 62) 8) 4) (Zmod.of_Z (2 ^ 32) 0) = true) by (vm_compute; reflexivity).
  destruct (step_bne_ne _ (A 62) (Zmod.add (A 62) 4) mem xa log tr1 _ _ F62 H10 H5 Hne Hal) as [tr2 E2].
  eexists; eexists. split; [exact E1|]. split.
  - unfold pcZ. cbn [getPc]. rewrite A_unsigned_62. unfold addr_of, Boot0.addr_of. lia.
  - split; [exact E2|]. split.
    + unfold pcZ. cbn [getPc]. rewrite A_plus8, A_unsigned by lia. reflexivity.
    + unfold Inv, FetchI. cbn [getMem getXAddrs getPc getNextPc]. exact (conj eq_refl (conj F61 (conj F62 (conj F63 F64)))).
Qed.

Lemma H_spin_isa : forall s : RM, pcZ s = addr_of 64 -> Inv s ->
  exists s', stepf s = Some s' /\ pcZ s' = addr_of 64 /\ Inv s'.
Proof.
  intros [regs pc npc mem xa log tr] Hpc (Hn & F61 & F62 & F63 & F64).
  unfold pcZ, FetchI in *. cbn [getMem getXAddrs getPc getNextPc getRegs] in *.
  apply pc_is_A in Hpc. subst pc.
  assert (Hal : Zmod.eqb (Zmod.umod (Zmod.add (A 64) (Zmod.of_Z (2 ^ 32) 0)) 4) (Zmod.of_Z (2 ^ 32) 0) = true) by (vm_compute; reflexivity).
  destruct (step_jal_self regs (A 64) npc mem xa log tr F64 Hal) as [tr1 E1].
  eexists. split; [exact E1|]. split.
  - unfold pcZ. cbn [getPc]. rewrite A_plus0, A_unsigned by lia. reflexivity.
  - unfold Inv, FetchI. cbn [getMem getXAddrs getPc getNextPc]. exact (conj eq_refl (conj F61 (conj F62 (conj F63 F64)))).
Qed.

Lemma H_mret_stuck_isa : forall s : RM, pcZ s = addr_of 63 -> Inv s -> stepf s = None.
Proof.
  intros [regs pc npc mem xa log tr] Hpc (Hn & F61 & F62 & F63 & F64).
  unfold pcZ, FetchI in *. cbn [getMem getXAddrs getPc getNextPc getRegs] in *.
  apply pc_is_A in Hpc. subst pc.
  exact (step_mret_stuck regs (A 63) npc mem xa log tr F63).
Qed.

Lemma dist_isa : addr_of 61 <> addr_of 63 /\ addr_of 64 <> addr_of 63.
Proof. unfold addr_of, Boot0.addr_of. split; lia. Qed.

(** Sûreté du saut au niveau ISA : [Boot0Safe.jump_safe] instancié sur le modèle [Run.run1 RV32IM] de [Minimal]. *)
Definition jump_safe_isa (Verified : Prop) := @Boot0Safe.jump_safe RM stepf pcZ a0Z Inv (addr_of 61) (addr_of 63) (addr_of 64) Verified
  H_ok_isa H_bad_isa H_spin_isa dist_isa.

(** Variante « queue intacte » : le contrat de retour de [verify] se réduit à [TailContract] (retour au pc 61, [a0 = 1] seulement
    si la vérification réussit, [Inv] à chaque état intermédiaire) ; aucune clause sur le pc. *)
Definition jump_safe_tail_isa (Verified : Prop) := @Boot0Safe.jump_safe_tail RM stepf pcZ a0Z Inv (addr_of 61) (addr_of 63) (addr_of 64) Verified
  H_ok_isa H_bad_isa H_spin_isa dist_isa H_mret_stuck_isa.
Check jump_safe_isa.
Check jump_safe_tail_isa.
Print Assumptions jump_safe_tail_isa.
Print Assumptions H_mret_stuck_isa.
Print Assumptions jump_safe_isa.
Print Assumptions H_ok_isa.
Print Assumptions H_bad_isa.
Print Assumptions H_spin_isa.
