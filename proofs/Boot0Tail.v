(** Jalon 6a (ii) (e) : l'invariant [Inv] de la queue de [boot0] à chaque état intermédiaire, à partir de l'état final.
    [Mono] ([Boot0Mono.v], [Boot0MonoX.v] : [stepf_mono]) dit qu'un pas ne fait que retirer des xaddrs et ne change que les octets
    retirés ; donc si les mots 61–64 sont lisibles et exécutables dans l'état de retour de [verify], ils l'étaient (mêmes octets)
    dans tous les états précédents ([FetchAt_Mono]) ; [nextPc = pc + 4] vient de [stepf_nextpc].
    Conclusion : [tail_contract] fournit [TailContract] de [Boot0Safe.v] à partir d'une seule exécution [steps n s_ent = Some s_ret]
    dont l'état final satisfait [Inv]. Aucun axiome (hors [functional_extensionality_dep] hérité), aucun [Admitted]. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require compiler.FlatToRiscvCommon.
Require coqutil.Map.Memory.
From AizelinSBProofs Require Boot0Safe.
From AizelinSBProofs Require Import Boot0Isa Boot0Mono Boot0MonoX.
Import riscv.Platform.RiscvMachine.
#[local] Existing Instances Boot0Isa.mem32 Boot0Isa.mem32_ok Boot0Isa.regs32 Boot0Isa.regs32_ok Boot0Isa.RV32I_bitwidth.
Open Scope Z_scope.

Lemma isXAddr1B_iff (a : bits 32) (xa : XAddrs) : isXAddr1B a xa = true <-> In a xa.
Proof.
  unfold isXAddr1B. split.
  - destruct (find (Zmod.eqb a) xa) as [x|] eqn:E; [|discriminate]. intros _.
    apply find_some in E as [Hin Hb].
    pose proof (Zmod.eqb_spec a x) as Hs. rewrite Hb in Hs. inversion Hs. subst. exact Hin.
  - intros Hin. destruct (find (Zmod.eqb a) xa) as [x|] eqn:E; [reflexivity|].
    exfalso. pose proof (find_none _ _ E a Hin) as H.
    pose proof (Zmod.eqb_spec a a) as Hs. rewrite H in Hs. inversion Hs. apply H0; reflexivity.
Qed.

Lemma isXAddr4B_mono (xa xa' : XAddrs) (a : bits 32) : (forall b, In b xa' -> In b xa) -> isXAddr4B a xa' = true -> isXAddr4B a xa = true.
Proof.
  intros Hs H. unfold isXAddr4B in *. repeat rewrite Bool.andb_true_iff in *.
  destruct H as [ [ [ H0 H1 ] H2 ] H3 ].
  repeat split; apply isXAddr1B_iff; apply Hs; apply isXAddr1B_iff; assumption.
Qed.

Lemma isXAddr4B_fp (xa : XAddrs) (a : bits 32) : isXAddr4B a xa = true -> forall b, In b (coqutil.Map.Memory.footprint a 4) -> In b xa.
Proof.
  intros H b Hb. unfold isXAddr4B in H. repeat rewrite Bool.andb_true_iff in H.
  destruct H as [ [ [ H0 H1 ] H2 ] H3 ]. rewrite isXAddr1B_iff in H0, H1, H2, H3.
  unfold coqutil.Map.Memory.footprint in Hb. cbn in Hb.
  destruct Hb as [ E | [ E | [ E | [ E | [] ] ] ] ]; rewrite <- E; clear E.
  - refine (eq_ind a (fun x => In x xa) H0 _ _). symmetry. exact (Zmod.add_0_r a).
  - exact H1.
  - exact H2.
  - exact H3.
Qed.

Lemma load_Z_mono (m m' : mem32) (xa' : XAddrs) (a : bits 32) z :
  (forall b, In b xa' -> map.get m' b = map.get m b) ->
  isXAddr4B a xa' = true ->
  coqutil.Map.Memory.load_Z m' a 4 = Some z -> coqutil.Map.Memory.load_Z m a 4 = Some z.
Proof.
  intros Hg Hx. unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
  assert (E : List.map (map.get m) (coqutil.Map.Memory.footprint a 4) = List.map (map.get m') (coqutil.Map.Memory.footprint a 4)).
  { apply map_ext_in. intros b Hb. symmetry. apply Hg. exact (isXAddr4B_fp _ _ Hx b Hb). }
  rewrite E. exact (fun H => H).
Qed.

Lemma FetchAt_Mono (m m' : RM) pc i : Mono m m' ->
  FetchAt (getMem m') (getXAddrs m') pc i -> FetchAt (getMem m) (getXAddrs m) pc i.
Proof.
  intros [Hx Hm] (H4 & z & Hl & Hd). split.
  - exact (isXAddr4B_mono _ _ _ Hx H4).
  - exists z. split; [|exact Hd]. exact (load_Z_mono _ _ _ _ _ Hm H4 Hl).
Qed.

(** Exécution de [n] pas du modèle ISA. *)
Notation stepsRM := (Boot0Safe.steps RM stepf).

Lemma Mono_steps n : forall s s', stepsRM n s = Some s' -> Mono s s'.
Proof.
  induction n as [|n IH]; intros s s' H; cbn in H.
  - inversion H; subst. apply Mono_refl.
  - destruct (stepf s) as [s1|] eqn:E; [|discriminate].
    eapply Mono_trans; [exact (stepf_mono _ _ E) | exact (IH _ _ H)].
Qed.

(** Un état atteint en [S k] pas est le résultat d'un pas. *)
Lemma steps_last k : forall s sk, stepsRM (S k) s = Some sk -> exists p, stepf p = Some sk.
Proof.
  induction k as [|k IH]; intros s sk H; cbn in H.
  - destruct (stepf s) as [s1|] eqn:E; [|discriminate]. inversion H; subst. exists s. exact E.
  - destruct (stepf s) as [s1|] eqn:E; [|discriminate]. exact (IH _ _ H).
Qed.

(** [Inv] à chaque état de l'exécution, à partir de l'état final : [s_ent] doit vérifier [nextPc = pc + 4]
    (vrai si c'est le résultat d'un pas, [stepf_nextpc]) ; les mots de la queue sont constants et exécutables de bout en bout. *)
Lemma Inv_back (s_ent s_ret : RM) n :
  stepsRM n s_ent = Some s_ret -> Inv s_ret -> getNextPc s_ent = Zmod.add (getPc s_ent) 4 ->
  forall k sk, (k <= n)%nat -> stepsRM k s_ent = Some sk -> Inv sk.
Proof.
  intros Hn HI Hnp k sk Hk Hsk.
  assert (Hr : stepsRM (n - k) sk = Some s_ret).
  { replace n with (k + (n - k))%nat in Hn by lia.
    rewrite (Boot0Safe.steps_plus RM stepf k (n - k) s_ent), Hsk in Hn. exact Hn. }
  pose proof (Mono_steps _ _ _ Hr) as Hm.
  assert (Hnp' : getNextPc sk = Zmod.add (getPc sk) 4).
  { destruct k as [|k'].
    - cbn in Hsk. inversion Hsk; subst. exact Hnp.
    - destruct (steps_last _ _ _ Hsk) as [p Hp]. exact (stepf_nextpc _ _ Hp). }
  destruct HI as (_ & F61 & F62 & F63 & F64).
  refine (conj Hnp' (conj _ (conj _ (conj _ _)))); eapply FetchAt_Mono; eassumption.
Qed.
Print Assumptions Inv_back.

(** Le contrat de retour de [verify], côté machine : à partir d'une exécution [n] pas qui finit à l'adresse de retour avec [Inv],
    [TailContract] est établi (c'est l'hypothèse de [jump_safe_tail_isa]). *)
Lemma tail_contract (Verified : Prop) (s_call s_ent s_ret : RM) n :
  stepf s_call = Some s_ent -> stepsRM n s_ent = Some s_ret ->
  pcZ s_ret = addr_of 61 -> Inv s_ret -> (a0Z s_ret = 1 -> Verified) ->
  Boot0Safe.TailContract RM stepf pcZ a0Z Inv (addr_of 61) Verified s_ent.
Proof.
  intros Hc Hn Hpc HI Hv.
  exists n, s_ret. refine (conj Hn (conj Hpc (conj _ Hv))).
  exact (Inv_back s_ent s_ret n Hn HI (stepf_nextpc _ _ Hc)).
Qed.
Print Assumptions tail_contract.

(** Sûreté du saut, forme finale côté machine ISA : l'appel [s_call -> s_ent], une exécution de [verify] de [n] pas qui revient au
    pc 61 avec [Inv], et le résultat [a0 = 1 -> Verified], suffisent. *)
Theorem jump_safe_run (Verified : Prop) (s_call s_ent s_ret : RM) n :
  stepf s_call = Some s_ent -> pcZ s_call <> addr_of 63 ->
  stepsRM n s_ent = Some s_ret -> pcZ s_ret = addr_of 61 -> Inv s_ret -> (a0Z s_ret = 1 -> Verified) ->
  forall m s, stepsRM m s_call = Some s -> pcZ s = addr_of 63 ->
    (forall k sk, (k < m)%nat -> stepsRM k s_call = Some sk -> pcZ sk <> addr_of 63) ->
    a0Z s = 1 /\ Verified.
Proof.
  intros Hc Hcall Hn Hpc HI Hv.
  exact (jump_safe_tail_isa Verified s_call s_ent Hc Hcall (tail_contract Verified s_call s_ent s_ret n Hc Hn Hpc HI Hv)).
Qed.
Print Assumptions jump_safe_run.
