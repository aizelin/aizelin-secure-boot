(** Jalon 6a (iii) : instanciation de [boot0_run] au blob rÃ©el ([BootPlan.blob_segs] : 16 segments, 2692 octets, message de 2824 octets). *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties coqutil.Word.Properties.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
From AizelinSBProofs Require Import Boot0Isa Boot0Steps Boot0Loop Boot0Copy Boot0Inst Boot0Inst2 Boot0Inst3 Boot0Inst4 Boot0Bytes Boot0Final Boot0Final2.
From AizelinSBProofs Require Boot0 Boot0Safe BootPlan.
Open Scope Z_scope.
Local Existing Instance Boot0Copy.mem32.
Local Existing Instance Boot0Copy.mem32_ok.
Local Existing Instance Boot0Copy.regs32.
Local Existing Instance Boot0Copy.regs32_ok.
Local Arguments W : simpl never.
Local Arguments map.get : simpl never.
Local Arguments Boot0.KC : simpl never. Local Arguments Boot0.CRED : simpl never. Local Arguments Boot0.TAB : simpl never.
Local Arguments Boot0.CST : simpl never. Local Arguments Boot0.PBUF : simpl never. Local Arguments Boot0.PS : simpl never.
Local Arguments Boot0.PW : simpl never.

(** Segments [(lo, longueur)] du blob, dans l'ordre de la table. *)
Definition blobL : list seg := List.map (fun z => (BootPlan.zlo z, BootPlan.zsize z)) BootPlan.blob_segs.
Definition blob_s0 : seg := (96, 120).
Definition blob_tl : list seg := List.tl blobL.
Lemma blobL_cons : blobL = blob_s0 :: blob_tl.
Proof. vm_compute. reflexivity. Qed.
Lemma blobL_len : Z.of_nat (length blobL) = 16.
Proof. vm_compute. reflexivity. Qed.
Lemma blobL_sumlen : sumlen blobL = 2692.
Proof. vm_compute. reflexivity. Qed.
Lemma blobL_sumlen_blob_len : sumlen blobL = BootPlan.blob_len.
Proof. vm_compute. reflexivity. Qed.

(** Mots de la table : [n] puis [lo], [len] de chaque segment (petit-boutiste, 32 bits). *)
Definition tab_words (l : list seg) : list Z := List.flat_map (fun p : seg => [fst p; snd p]) l.

Definition WordsAt (m : mem32) (a : Z) (ws : list Z) : Prop :=
  forall i, (i < length ws)%nat -> Memory.load_Z m (W (a + 4 * Z.of_nat i)) 4 = Some (nth i ws 0).

Lemma TabAt_of m l : forall p, WordsAt m p (tab_words l) -> TabAt m p l.
Proof.
  induction l as [|[lo len] r IH]; intros p H; cbn [TabAt]; [exact I|].
  unfold tab_words in H; cbn [flat_map fst snd app] in H.
  fold (tab_words r) in H.
  refine (conj _ (conj _ _)).
  - specialize (H 0%nat ltac:(cbn; lia)). replace (p + 4 * Z.of_nat 0) with p in H by (cbn; lia). exact H.
  - specialize (H 1%nat ltac:(cbn; lia)). replace (p + 4 * Z.of_nat 1) with (p + 4) in H by (cbn; lia). exact H.
  - apply IH. intros i Hi. specialize (H (S (S i)) ltac:(cbn; lia)).
    cbn [nth] in H. rewrite Nat2Z.inj_succ in H. rewrite Nat2Z.inj_succ in H.
    replace (p + 8 + 4 * Z.of_nat i) with (p + 4 * (Z.succ (Z.succ (Z.of_nat i)))) by lia. exact H.
Qed.

Lemma sumlen_nonneg r : Forall (fun p : seg => 0 < snd p) r -> 0 <= sumlen r.
Proof.
  induction r as [|[a b] r IH]; intros H; cbn [sumlen]; [lia|].
  inversion H as [|? ? H1 H2]; subst. cbn [snd] in H1. specialize (IH H2). lia.
Qed.

Lemma SegsOK_of m : forall l d, 16384 <= d -> d + sumlen l <= 32768 ->
  Forall (fun p : seg => 0 < snd p /\ snd p mod 4 = 0 /\ 0 <= fst p /\ fst p + snd p <= 16384) l ->
  Present m 0 16384 -> SegsOK m d l.
Proof.
  induction l as [|[lo len] r IH]; intros d Hd Hs HF HP; cbn [SegsOK]; [exact I|].
  inversion HF as [|? ? H1 H2]; subst. cbn [fst snd sumlen] in *.
  assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
  destruct H1 as (A & B & C & D).
  assert (Hr : 0 <= sumlen r).
  { apply sumlen_nonneg. eapply Forall_impl; [|exact H2]. cbn beta. intros [a b] (E & _). exact E. }
  refine (conj C (conj A (conj B (conj _ (conj (or_introl D) (conj Hd (conj _ (conj _ _)))))))).
  - lia.
  - lia.
  - intros a Ha. apply HP; lia.
  - apply IH; [lia|lia|exact H2|exact HP].
Qed.

Lemma blobL_forall : Forall (fun p : seg => 0 < snd p /\ snd p mod 4 = 0 /\ 0 <= fst p /\ fst p + snd p <= 16384) blobL.
Proof.
  vm_compute blobL. repeat constructor; vm_compute; try reflexivity; intros; discriminate.
Qed.

Lemma blob_SegsOK m0 : Present m0 0 16384 -> SegsOK m0 (Boot0.PBUF + 64 + 4 + 8 * 16) blobL.
Proof.
  intros HP. pose proof PBUF_val as PV.
  apply SegsOK_of; [lia| |exact blobL_forall|exact HP].
  rewrite blobL_sumlen. lia.
Qed.

(** Hypothèse sur la table : les 33 mots à [TAB] valent [16] puis [lo], [len] de chaque segment. *)
Definition BlobTable (m0 : mem32) : Prop :=
  Memory.load_Z m0 (W Boot0.TAB) 4 = Some 16 /\ WordsAt m0 (Boot0.TAB + 4) (tab_words blobL).

Theorem boot0_run_blob (m0 : mem32) (x0 : @XAddrs 32) (HC : CodeF m0 x0) (regs : regs32) log k :
  Present m0 0 16384 -> Present m0 16384 32768 ->
  (forall a, Boot0.KC <= a < Boot0.KC + 640 -> exists b, map.get m0 (W a) = Some b) ->
  (forall a, Boot0.CRED <= a < Boot0.CRED + 96 -> exists b, map.get m0 (W a) = Some b) ->
  BlobTable m0 ->
  (forall a, Boot0.TAB <= a < Boot0.TAB + 132 -> exists b, map.get m0 (W a) = Some b) ->
  exists regs' m' x' k' cnt,
    Boot0Safe.steps RM stepf cnt (SM regs (Boot0.addr_of 0) m0 x0 log k) = Some (SM regs' (Boot0.addr_of 60) m' x' log k') /\
    map.get regs' 2 = Some (W 32768) /\ map.get regs' 10 = Some (W Boot0.PBUF) /\
    map.get regs' 11 = Some (W 2888) /\ map.get regs' 12 = Some (W Boot0.PS) /\
    map.get regs' 13 = Some (W Boot0.CST) /\ map.get regs' 14 = Some (W 16384) /\
    Stable m0 m' x0 x' 16384 32768 /\ Present m' 16384 32768 /\
    bytesZ m' Boot0.PBUF 2888 =
      bytesZ m0 Boot0.CRED 64 ++ (bytesZ m0 Boot0.TAB 132 ++ concat (List.map (fun p : Z * Z => bytesZ m0 (fst p) (snd p)) blobL)) /\
    bytesZ m' Boot0.PS 32 = bytesZ m0 (Boot0.CRED + 64) 32 /\
    bytesZ m' (Boot0.PW + 1968) 640 = bytesZ m0 Boot0.KC 640.
Proof.
  intros HP0 HP HK HR (HT0 & HW) HTb. pose proof PBUF_val as PV.
  pose proof (TabAt_of m0 blobL _ HW) as HTab.
  pose proof (blob_SegsOK m0 HP0) as HSeg.
  assert (Hn : Z.of_nat (length (blob_s0 :: blob_tl)) = 16) by (rewrite <- blobL_cons; exact blobL_len).
  assert (Hs : sumlen (blob_s0 :: blob_tl) = 2692) by (rewrite <- blobL_cons; exact blobL_sumlen).
  rewrite blobL_cons in HTab, HSeg.
  pose proof (boot0_run m0 x0 HC regs log k blob_s0 blob_tl) as R. cbv zeta in R.
  rewrite Hn in R. rewrite Hs in R. rewrite <- blobL_cons in R.
  destruct (R HP HK HR HT0 ltac:(intros a Ha; apply HTb; lia) HTab HSeg ltac:(lia))
    as (regs' & m' & x' & k' & cnt & E & G2 & G10 & G11 & G12 & G13 & G14 & St & Pr & B1 & B2 & B3 & _).
  exists regs', m', x', k', cnt.
  exact (conj E (conj G2 (conj G10 (conj G11 (conj G12 (conj G13 (conj G14 (conj St (conj Pr (conj B1 (conj B2 B3))))))))))).
Qed.
Print Assumptions boot0_run_blob.
