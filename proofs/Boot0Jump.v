(** Jalon 6a (ii) (4b), points (3) et (4) : le saut [jal ra, verify] de [boot0] (indice 60), son raccord à [verify_run]
    (instanciation sur la machine à métriques) et la chaîne finale « premier état au [mret] : [a0 = 1] et [Verified] ». *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimal.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require compiler.FlatToRiscvCommon.
Require Import coqutil.Map.Properties compiler.regs_initialized compiler.Registers.
From AizelinSBProofs Require Boot0Safe.
From AizelinSBProofs Require Import BootPlan Boot0Isa Boot0Tail Boot0Metric Boot0Verify Boot0Call Boot0Fetch.
From AizelinSB Require Ed25519.
Require Import coqutil.Byte compiler.SeparationLogic.
Import riscv.Platform.RiscvMachine.
Open Scope Z_scope.
#[local] Existing Instances Boot0Isa.mem32 Boot0Isa.mem32_ok Boot0Isa.regs32 Boot0Isa.regs32_ok Boot0Isa.RV32I_bitwidth.
#[local] Existing Instance riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage.
#[local] Existing Instance riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams.

(** [jal ra, off] : saute en [pc + off] (cible alignée : hypothèse), [ra := pc + 4] ; la trace reste [Some _]. *)
Lemma step_jal regs pc npc (mem : mem32) xa log k off :
  FetchAt mem xa pc (I_ (Jal 1 off)) ->
  Zmod.eqb (Zmod.umod (Zmod.add pc (Zmod.of_Z _ off)) 4) (Zmod.of_Z _ 0) = true ->
  exists k', stepf (mkRiscvMachine regs pc npc mem xa log (Some k)) =
     Some (mkRiscvMachine (map.put regs 1 (Zmod.add pc (Zmod.of_Z _ 4))) (Zmod.add pc (Zmod.of_Z _ off))
             (Zmod.add (Zmod.add pc (Zmod.of_Z _ off)) 4) mem xa log (Some k')).
Proof.
  intros (Hx & z & Hl & Hd) Hal.
  run1_prep Hd.
  repeat first [rw_eqb Hal | progress cbn].
  eexists. reflexivity.
Qed.
Print Assumptions step_jal.

(** * Du pas [RM] au pas [MRM] *)
Lemma stepM_of_stepf (m : MRM) X : stepf (getMachine m) = Some X -> exists m', stepM m = Some m' /\ getMachine m' = X.
Proof.
  intros H. unfold stepM. destruct (run1M m) as [ [u|] m1 ] eqn:E.
  - exists m1. split; [reflexivity|].
    unfold stepf in H. rewrite (Proj_run1 _ _ _ E) in H. inversion H; subst. reflexivity.
  - unfold stepf in H. rewrite (Proj_run1 _ _ _ E) in H. discriminate.
Qed.

Lemma stepsM_of_stepsRM n : forall (m : MRM) X, stepsRM n (getMachine m) = Some X ->
  exists m', stepsM n m = Some m' /\ getMachine m' = X.
Proof.
  induction n as [|n IH]; intros m X H; cbn in H.
  - inversion H; subst. exists m. split; reflexivity.
  - destruct (stepf (getMachine m)) as [X1|] eqn:E; [|discriminate].
    destruct (stepM_of_stepf _ _ E) as (m1 & Hm1 & Hg).
    subst X1. destruct (IH _ _ H) as (m' & Hn & Hg'). exists m'. split; [|exact Hg'].
    cbn. rewrite Hm1. exact Hn.
Qed.

(** * [machine_ok] sur la machine à métriques ([Rexec] quelconque) *)
Definition MOK (p sl sh : bits 32) (mH : mem32) (Rd Re : mem32 -> Prop) (m : MRM) : Prop :=
  @LowerPipeline.machine_ok RV32IM 32 _ regs32 mem32 (OState MRM) _ _ p sl sh Ed25519J5Size.instrs_of mH Rd Re m.

(** Le [jal ra, _] ne change que [pc], [nextPc], [ra] et la trace : [machine_ok] passe de [s] à [s']. *)
Lemma MOK_jal p sl sh mH Rd Re (s s' : MRM) v :
  getMem (getMachine s') = getMem (getMachine s) ->
  getXAddrs (getMachine s') = getXAddrs (getMachine s) ->
  getRegs (getMachine s') = map.put (getRegs (getMachine s)) 1 v ->
  Zmod.unsigned (getPc (getMachine s')) mod 4 = 0 ->
  getNextPc (getMachine s') = Zmod.add (getPc (getMachine s')) 4 ->
  MOK p sl sh mH Rd Re s -> MOK p sl sh mH Rd Re s'.
Proof.
  intros Hm Hx Hr Hpc Hnpc. unfold MOK, LowerPipeline.machine_ok.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7).
  refine (conj _ (conj _ (conj Hpc (conj Hnpc (conj _ (conj _ _)))))).
  - rewrite Hm. exact H1.
  - rewrite Hx. exact H2.
  - rewrite Hr. apply regs_initialized_put. exact H5.
  - rewrite Hr. rewrite map.get_put_diff; [exact H6 | cbv; discriminate].
  - exact I.
Qed.

Lemma ARC_jal (regs : regs32) v argvals :
  LowerPipeline.arg_regs_contain regs argvals ->
  LowerPipeline.arg_regs_contain (map.put regs 1 v) argvals.
Proof.
  unfold LowerPipeline.arg_regs_contain. intros H.
  apply map.getmany_of_list_put_diff; [apply ra_not_in_arg_regs | exact H].
Qed.
Print Assumptions MOK_jal.
Print Assumptions ARC_jal.
Print Assumptions stepsM_of_stepsRM.

(** * Le saut [jal ra, verify] (indice 60) *)
Definition P_FUNCS : bits 32 := Zmod.of_Z _ BootPlan.verify_base.
Definition JOFF : Z := Boot0.VERIFY - addr_of 60.
(** [cbn] ne doit jamais déplier ces constantes ([VERIFY] dépend de la taille de l'image compilée). *)
#[local] Arguments P_FUNCS : simpl never.
#[local] Arguments JOFF : simpl never.
#[local] Arguments A : simpl never.
#[local] Arguments addr_of : simpl never.
#[local] Arguments verify_pos : simpl never.

Lemma verify_pos_val : verify_pos = BootPlan.verify_entry_off.
Proof. rewrite BootPlan.verify_entry_val. vm_compute. reflexivity. Qed.

Lemma jal_target : Zmod.add (A 60) (Zmod.of_Z _ JOFF) = Zmod.add P_FUNCS (Zmod.of_Z _ verify_pos).
Proof. vm_compute. reflexivity. Qed.

Lemma jal_aligned : Zmod.eqb (Zmod.umod (Zmod.add (A 60) (Zmod.of_Z _ JOFF)) 4) (Zmod.of_Z _ 0) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma jal_pc_mod4 : Zmod.unsigned (Zmod.add (A 60) (Zmod.of_Z _ JOFF)) mod 4 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma ret_mod4 : Zmod.unsigned (A 61) mod 4 = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma jal_enter p sl sh mH Rd Re (s : MRM) kL :
  FetchI (getMachine s) 60 (I_ (Jal RegisterNames.ra JOFF)) ->
  getPc (getMachine s) = A 60 ->
  getTrace (getMachine s) = Some kL ->
  MOK p sl sh mH Rd Re s ->
  exists s' k', stepM s = Some s' /\ MOK p sl sh mH Rd Re s' /\
    getPc (getMachine s') = Zmod.add P_FUNCS (Zmod.of_Z _ verify_pos) /\
    map.get (getRegs (getMachine s')) RegisterNames.ra = Some (A 61) /\
    (forall argvals, LowerPipeline.arg_regs_contain (getRegs (getMachine s)) argvals ->
                     LowerPipeline.arg_regs_contain (getRegs (getMachine s')) argvals) /\
    getLog (getMachine s') = getLog (getMachine s) /\ getTrace (getMachine s') = Some k'.
Proof.
  intros HF Hpc Htr Hok.
  destruct s as [m mc]. destruct m as [regs pc npc mem xa log tr].
  unfold FetchI in HF.
  assert (HF' : FetchAt mem xa (A 60) (I_ (Jal RegisterNames.ra JOFF))) by exact HF. clear HF.
  assert (Hpc' : pc = A 60) by exact Hpc. assert (Htr' : tr = Some kL) by exact Htr. clear Hpc Htr. subst pc tr.
  rename HF' into HF.
  destruct (step_jal regs (A 60) npc mem xa log kL JOFF HF jal_aligned) as [k' Hstep].
  destruct (stepM_of_stepf (mkMetricRiscvMachine (mkRiscvMachine regs (A 60) npc mem xa log (Some kL)) mc) _ Hstep) as (s' & Hs' & Hg).
  exists s', k'. refine (conj Hs' (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - refine (MOK_jal p sl sh mH Rd Re _ s' (A 61) _ _ _ _ _ Hok); rewrite Hg; cbn.
    + reflexivity.
    + reflexivity.
    + f_equal; try exact (A_succ 60).
    + exact jal_pc_mod4.
    + reflexivity.
  - rewrite Hg. exact jal_target.
  - rewrite Hg. cbn [getRegs]. rewrite map.get_put_same. f_equal; try exact (A_succ 60).
  - intros argvals H. rewrite Hg. cbn [getRegs]. apply ARC_jal. exact H.
  - rewrite Hg. reflexivity.
  - rewrite Hg. reflexivity.
Qed.
Print Assumptions jal_enter.

(** * Le résultat de [verify] : [a0] *)
Lemma arc1 (regs : regs32) ok : LowerPipeline.arg_regs_contain regs [ok] -> map.get regs 10 = Some ok.
Proof.
  unfold LowerPipeline.arg_regs_contain. intros H.
  assert (E : List.firstn (List.length [ok]) (reg_class.all reg_class.arg) = [10]) by reflexivity.
  rewrite E in H. unfold map.getmany_of_list in H. cbn in H.
  change (match map.get regs 10 with Some x => Some [x] | None => None end = Some [ok]) in H.
  revert H. destruct (map.get regs 10) as [x|].
  - intros H. cbn in H. inversion H. reflexivity.
  - intros H. cbn in H. discriminate.
Qed.

(** La signature est valide (la conclusion de la spécification de [ed25519_verify]). *)
Definition VerOK (Rb Ab Mb Sb : list byte) : Prop :=
  Ed25519.verify (List.map Byte.byte.unsigned Ab) (List.map Byte.byte.unsigned Mb)
    (List.map Byte.byte.unsigned Rb ++ List.map Byte.byte.unsigned Sb) = true.

(** * Énoncé final (4) : depuis [s_call] (qui exécute [jal ra, verify], indice 60), sous [VerifyPre] et [machine_ok] initiaux,
    le premier état au [mret] (indice 63) a [a0 = 1] et la signature est valide.
    [HInv] est l'hypothèse attendue de [Boot0Fetch.v] ([Inv_of_machine_ok]) : tout état vérifiant [machine_ok] avec le même
    [Rexec] (qui contient [boot0]) vérifie [Inv]. *)
Theorem verify_jump_safe sl sh (mH : mem32) (Rd Re : mem32 -> Prop) pbuf len pS pC pW (Rb Ab Mb Sb : list byte)
  (HInv : forall (mH' : mem32) (s : MRM), MOK P_FUNCS sl sh mH' Rd Re s -> Inv (getMachine s))
  (s_call : MRM) kL :
  VerifyPre mH pbuf len pS pC pW Rb Ab Mb Sb ->
  Ed25519J5Size.stack_words <= Zmod.unsigned (Zmod.sub sh sl) / SeparationLogic.bytes_per_word ->
  Zmod.unsigned (Zmod.sub sh sl) mod SeparationLogic.bytes_per_word = 0 ->
  MOK P_FUNCS sl sh mH Rd Re s_call ->
  FetchI (getMachine s_call) 60 (I_ (Jal RegisterNames.ra JOFF)) ->
  getPc (getMachine s_call) = A 60 ->
  getTrace (getMachine s_call) = Some kL ->
  LowerPipeline.arg_regs_contain (getRegs (getMachine s_call)) [pbuf; len; pS; pC; pW] ->
  forall m s, stepsM m s_call = Some s -> pcZ (getMachine s) = addr_of 63 ->
    (forall k sk, (k < m)%nat -> stepsM k s_call = Some sk -> pcZ (getMachine sk) <> addr_of 63) ->
    a0Z (getMachine s) = 1 /\ VerOK Rb Ab Mb Sb.
Proof.
  intros Hpre Hst1 Hst2 Hok HF Hpc Htr Hargs m s Hm Hpcs Hfirst.
  destruct (jal_enter P_FUNCS sl sh mH Rd Re s_call kL HF Hpc Htr Hok)
    as (s_ent & k' & Hent & Hok' & Hpc' & Hra & Harg' & Hlog' & Htr').
  destruct (verify_run P_FUNCS sh (A 61) [] k') as (f & pick_sp & Hrun).
  pose proof (verify_call pick_sp pbuf len pS pC pW Rb Ab Mb Sb mH [] (getLog (getMachine s_call))
                bedrock2.MetricLogging.EmptyMetricLog Hpre) as Hcall.
  specialize (Hrun (getLog (getMachine s_call)) mH [pbuf; len; pS; pC; pW] bedrock2.MetricLogging.EmptyMetricLog _
                (VerifyPost (getLog (getMachine s_call)) Rb Ab Mb Sb) sl Rd Re s_ent
                nodup_fs_total Hcall verify_pos_ok Hst1 Hst2 Hpc' Hra ret_mod4 (Harg' _ Hargs)
                (eq_trans Hlog' eq_refl) Htr' eq_refl Hok').
  destruct (runsTo_steps _ _ Hrun) as (n & s_ret & Hn & HP).
  destruct HP as (kH' & mH' & retvals & Harg & (mcH' & _ & Hpost) & _ & _ & Hpcr & Hokr).
  unfold VerifyPost in Hpost. cbv beta in Hpost.
  destruct Hpost as (_ & ok & Hrets & _ & Hiff). subst retvals.
  assert (Ha0 : map.get (getRegs (getMachine s_ret)) 10 = Some ok) by exact (arc1 _ _ Harg).
  assert (HIs : Inv (getMachine s_ret)) by exact (HInv mH' s_ret Hokr).
  assert (Hv : a0Z (getMachine s_ret) = 1 -> VerOK Rb Ab Mb Sb).
  { unfold a0Z. rewrite Ha0. exact (proj1 Hiff). }
  assert (Hpr : pcZ (getMachine s_ret) = addr_of 61).
  { refine (eq_trans (f_equal Zmod.unsigned Hpcr) _). apply A_unsigned. lia. }
  assert (Hc60 : pcZ (getMachine s_call) <> addr_of 63).
  { assert (E : pcZ (getMachine s_call) = addr_of 60).
    { refine (eq_trans (f_equal Zmod.unsigned Hpc) _). apply A_unsigned. lia. }
    rewrite E. unfold addr_of, Boot0.addr_of. lia. }
  refine (jump_safe_run (VerOK Rb Ab Mb Sb) (getMachine s_call) (getMachine s_ent) (getMachine s_ret) n
            (stepM_stepf _ _ Hent) Hc60 (stepsM_stepsRM n _ _ Hn) Hpr HIs Hv
            m (getMachine s) (stepsM_stepsRM m _ _ Hm) Hpcs _).
  intros k sk Hk Hsk.
  destruct (stepsM_of_stepsRM k s_call sk Hsk) as (mk & Hmk & Hg). subst sk.
  exact (Hfirst k mk Hk Hmk).
Qed.
Print Assumptions verify_jump_safe.

(** * Énoncé final sans hypothèse : [Rexec] contient [boot0] posé en [A 0] ([Inv_of_machine_ok] de [Boot0Fetch.v]) *)
Definition REXEC (Rexec0 : mem32 -> Prop) : mem32 -> Prop := (program RV32IM (A 0) Boot0.boot0_prog * Rexec0)%sep.

Theorem verify_jump_safe_boot0 sl sh (mH : mem32) (Rd Rexec0 : mem32 -> Prop) pbuf len pS pC pW (Rb Ab Mb Sb : list byte)
  (s_call : MRM) kL :
  VerifyPre mH pbuf len pS pC pW Rb Ab Mb Sb ->
  Ed25519J5Size.stack_words <= Zmod.unsigned (Zmod.sub sh sl) / SeparationLogic.bytes_per_word ->
  Zmod.unsigned (Zmod.sub sh sl) mod SeparationLogic.bytes_per_word = 0 ->
  MOK P_FUNCS sl sh mH Rd (REXEC Rexec0) s_call ->
  FetchI (getMachine s_call) 60 (I_ (Jal RegisterNames.ra JOFF)) ->
  getPc (getMachine s_call) = A 60 ->
  getTrace (getMachine s_call) = Some kL ->
  LowerPipeline.arg_regs_contain (getRegs (getMachine s_call)) [pbuf; len; pS; pC; pW] ->
  forall m s, stepsM m s_call = Some s -> pcZ (getMachine s) = addr_of 63 ->
    (forall k sk, (k < m)%nat -> stepsM k s_call = Some sk -> pcZ (getMachine sk) <> addr_of 63) ->
    a0Z (getMachine s) = 1 /\ VerOK Rb Ab Mb Sb.
Proof.
  intros. refine (verify_jump_safe sl sh mH Rd (REXEC Rexec0) pbuf len pS pC pW Rb Ab Mb Sb _ s_call kL
                    H H0 H1 H2 H3 H4 H5 H6 m s H7 H8 H9).
  intros mH' s' Hm'. exact (Inv_of_machine_ok P_FUNCS sl sh Ed25519J5Size.instrs_of mH' Rd Rexec0 s' Hm').
Qed.
Print Assumptions verify_jump_safe_boot0.
