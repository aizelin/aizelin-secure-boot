(** Jalon 6a (iii), MOK de [s_call], étape (5) : lemmes sur les octets de [m'] et décomposition de [m'] en trois [putmany]. *)
From Stdlib Require Import ZArith Lia List Zmod.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ coqutil.Byte.
Require Import coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimal.
Require Import coqutil.Map.Properties compiler.regs_initialized compiler.Registers compiler.SeparationLogic.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
From AizelinSBProofs Require Import Boot0Isa Boot0Loop Boot0Copy Boot0Inst Boot0Inst3 Boot0Bytes Boot0Final Boot0Final2 Boot0Regs Boot0MokChain Boot0Metric Boot0Call Boot0Jump Boot0Mok Boot0Tail.
From AizelinSBProofs Require Boot0 Boot0Safe Ed25519J5Size.
From AizelinSB Require Sha512 Sha512Sched.
Import riscv.Platform.RiscvMachine.
Local Open Scope Z_scope.
#[local] Existing Instances Boot0Isa.mem32 Boot0Isa.mem32_ok Boot0Isa.regs32 Boot0Isa.regs32_ok Boot0Isa.RV32I_bitwidth.
#[local] Existing Instance riscv.Platform.MetricMinimal.IsMetricRiscvMachineWithLeakage.
#[local] Existing Instance riscv.Platform.MetricMinimal.MetricMinimalMetricPrimitivesParams.
Local Existing Instance Boot0Copy.mem32.
Local Existing Instance Boot0Copy.mem32_ok.
Local Arguments W : simpl never.
Local Arguments map.get : simpl never.

Lemma bytesN_present (m : mem32) : forall n s,
  (forall i, 0 <= i < Z.of_nat n -> exists b, map.get m (W (s + i)) = Some b) ->
  exists B : list Init.Byte.byte, List.length B = n /\ bytesN m s n = List.map Some B.
Proof.
  induction n as [|n IH]; intros s H.
  - exists []. split; reflexivity.
  - destruct (H 0 ltac:(lia)) as [b Hb]. replace (s + 0) with s in Hb by lia.
    destruct (IH (s + 1)) as (B & HB1 & HB2).
    + intros i Hi. replace (s + 1 + i) with (s + (i + 1)) by lia. apply H. lia.
    + exists (b :: B). split; [cbn; lia|]. cbn [bytesN List.map]. rewrite Hb, HB2. reflexivity.
Qed.

Lemma bytesN_nth (m : mem32) : forall n s (B : list Init.Byte.byte), bytesN m s n = List.map Some B ->
  forall i, 0 <= i < Z.of_nat n -> map.get m (W (s + i)) = nth_error B (Z.to_nat i).
Proof.
  induction n as [|n IH]; intros s B H i Hi; [lia|].
  destruct B as [|b B]; [discriminate|].
  cbn [bytesN List.map] in H. injection H as H1 H2.
  destruct (Z.eq_dec i 0) as [->|Hne].
  - replace (s + 0) with s by lia. exact H1.
  - replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by lia. cbn [nth_error].
    replace (s + i) with (s + 1 + (i - 1)) by lia. apply IH; [exact H2|lia].
Qed.

Lemma owl_in (p : Z) (B : list Init.Byte.byte) a :
  0 <= p -> p + Z.of_nat (List.length B) <= 2 ^ 32 -> p <= a < p + Z.of_nat (List.length B) ->
  map.get (map.of_list_word_at (W p) B) (W a) = nth_error B (Z.to_nat (a - p)).
Proof.
  intros H0 H1 H2. rewrite map.get_of_list_word_at by first [lia|exact Boot0Copy.mem32_ok]. f_equal. f_equal.
  pose proof (Nat2Z.is_nonneg (List.length B)) as Hnn.
  unfold W. rewrite Zmod.unsigned_sub, !Zmod.unsigned_of_Z.
  assert (a mod 2 ^ 32 = a) by (apply Z.mod_small; lia).
  assert (p mod 2 ^ 32 = p) by (apply Z.mod_small; lia).
  rewrite H, H3. apply Z.mod_small. lia.

Qed.

Lemma owl_out (p : Z) (B : list Init.Byte.byte) a :
  0 <= p < 2 ^ 32 -> p + Z.of_nat (List.length B) <= 2 ^ 32 -> 0 <= a < 2 ^ 32 -> ~ (p <= a < p + Z.of_nat (List.length B)) ->
  map.get (map.of_list_word_at (W p) B) (W a) = None.
Proof.
  intros H0 H1 Ha H2. rewrite map.get_of_list_word_at by first [lia|exact Boot0Copy.mem32_ok]. apply nth_error_None.
  pose proof (Nat2Z.is_nonneg (List.length B)) as Hnn.
  unfold W. rewrite Zmod.unsigned_sub, !Zmod.unsigned_of_Z.
  assert (a mod 2 ^ 32 = a) by (apply Z.mod_small; lia).
  assert (p mod 2 ^ 32 = p) by (apply Z.mod_small; lia).
  rewrite H, H3.
  destruct (Z_lt_le_dec a p) as [Hl|Hl].
  - replace ((a - p) mod 2 ^ 32) with (a - p + 2 ^ 32) by (apply Z.mod_unique_pos with (q := -1); lia). lia.
  - replace ((a - p) mod 2 ^ 32) with (a - p) by (symmetry; apply Z.mod_small; lia). lia.
Qed.

Lemma split3 (m0 m' : mem32) (p1 p2 p3 : Z) (B1 B2 B3 : list Init.Byte.byte) :
  0 <= p1 < 2 ^ 32 -> 0 <= p2 < 2 ^ 32 -> 0 <= p3 < 2 ^ 32 ->
  p1 + Z.of_nat (List.length B1) <= 2 ^ 32 -> p2 + Z.of_nat (List.length B2) <= 2 ^ 32 -> p3 + Z.of_nat (List.length B3) <= 2 ^ 32 ->
  (p1 + Z.of_nat (List.length B1) <= p2 \/ p2 + Z.of_nat (List.length B2) <= p1) ->
  (p2 + Z.of_nat (List.length B2) <= p3 \/ p3 + Z.of_nat (List.length B3) <= p2) ->
  (p1 + Z.of_nat (List.length B1) <= p3 \/ p3 + Z.of_nat (List.length B3) <= p1) ->
  (forall a, 0 <= a < 2 ^ 32 -> ~ (p1 <= a < p1 + Z.of_nat (List.length B1)) -> ~ (p2 <= a < p2 + Z.of_nat (List.length B2)) ->
     ~ (p3 <= a < p3 + Z.of_nat (List.length B3)) -> map.get m' (W a) = map.get m0 (W a)) ->
  (forall i, 0 <= i < Z.of_nat (List.length B1) -> map.get m' (W (p1 + i)) = nth_error B1 (Z.to_nat i)) ->
  (forall i, 0 <= i < Z.of_nat (List.length B2) -> map.get m' (W (p2 + i)) = nth_error B2 (Z.to_nat i)) ->
  (forall i, 0 <= i < Z.of_nat (List.length B3) -> map.get m' (W (p3 + i)) = nth_error B3 (Z.to_nat i)) ->
  m' = map.putmany (map.putmany (map.putmany m0 (map.of_list_word_at (W p1) B1)) (map.of_list_word_at (W p2) B2))
         (map.of_list_word_at (W p3) B3).
Proof.
  intros P1 P2 P3 Q1 Q2 Q3 D12 D23 D13 Hout Hi1 Hi2 Hi3.
  apply map.map_ext. intros k.
  assert (Hk : k = W (Zmod.unsigned k)) by (unfold W; rewrite Zmod.of_Z_unsigned; reflexivity).
  pose proof (Zmod.unsigned_range k) as Rk.
  remember (Zmod.unsigned k) as a eqn:Ea. rewrite Hk. clear Hk Ea k.
  rewrite !map.get_putmany_dec.
  assert (Hmid : forall (B : list Init.Byte.byte) j (d : option Init.Byte.byte), nth_error B j <> None ->
            match nth_error B j with Some v => Some v | None => d end = nth_error B j).
  { intros B j d H. destruct (nth_error B j); [reflexivity|congruence]. }
  assert (Hcase : (p1 <= a < p1 + Z.of_nat (List.length B1)) \/ (p2 <= a < p2 + Z.of_nat (List.length B2)) \/
                  (p3 <= a < p3 + Z.of_nat (List.length B3)) \/
                  (~ (p1 <= a < p1 + Z.of_nat (List.length B1)) /\ ~ (p2 <= a < p2 + Z.of_nat (List.length B2)) /\ ~ (p3 <= a < p3 + Z.of_nat (List.length B3)))) by lia.
  destruct Hcase as [H1 | Hc].
  { rewrite (owl_out p3 B3 a) by lia. rewrite (owl_out p2 B2 a) by lia. rewrite (owl_in p1 B1 a) by lia.
    cbv match. rewrite Hmid by (apply nth_error_Some; lia).
    pose proof (Hi1 (a - p1) ltac:(lia)) as E1. replace (p1 + (a - p1)) with a in E1 by lia. exact E1. }
  destruct Hc as [H2 | Hc].
  { rewrite (owl_out p3 B3 a) by lia. rewrite (owl_in p2 B2 a) by lia. rewrite (owl_out p1 B1 a) by lia. cbv match.
    pose proof (Hi2 (a - p2) ltac:(lia)) as E1. replace (p2 + (a - p2)) with a in E1 by lia. rewrite E1.
    destruct (nth_error B2 (Z.to_nat (a - p2))) eqn:E; [reflexivity|]. exfalso. revert E. apply nth_error_Some. lia. }
  destruct Hc as [H3 | Hc].
  { rewrite (owl_in p3 B3 a) by lia. rewrite Hmid by (apply nth_error_Some; lia).
    pose proof (Hi3 (a - p3) ltac:(lia)) as E1. replace (p3 + (a - p3)) with a in E1 by lia. exact E1. }
  rewrite (owl_out p3 B3 a) by lia. rewrite (owl_out p2 B2 a) by lia. rewrite (owl_out p1 B1 a) by lia.
  cbv match. apply Hout; lia.
Qed.
Print Assumptions split3.

Lemma sumlen_hi m0 : forall r d, SegsOK m0 d r -> d <= 32768 -> d + sumlen r <= 32768.
Proof.
  induction r as [|[a b] r IH]; intros d HO Hd; cbn [sumlen]; [lia|].
  destruct HO as (_ & H0 & _ & _ & _ & _ & H7 & _ & HO).
  specialize (IH _ HO ltac:(lia)). lia.
Qed.

Lemma VerifyPre_info mH pbuf len pS pC pW Rb Ab Mb Sb : VerifyPre mH pbuf len pS pC pW Rb Ab Mb Sb ->
  List.length Rb = 32%nat /\ List.length Ab = 32%nat /\ List.length Sb = 32%nat /\
  Zmod.unsigned len = Z.of_nat (List.length (Rb ++ Ab ++ Mb)).
Proof.
  unfold VerifyPre. intros H.
  repeat match goal with H : exists _, _ |- _ => destruct H end.
  match goal with H : _ /\ _ |- _ => destruct H as (_ & L1 & L2 & L3 & L4 & _) end.
  repeat split; assumption.
Qed.

Lemma arc5 (regs : regs32) a b c d e :
  map.get regs 10 = Some a -> map.get regs 11 = Some b -> map.get regs 12 = Some c ->
  map.get regs 13 = Some d -> map.get regs 14 = Some e ->
  LowerPipeline.arg_regs_contain regs [a; b; c; d; e].
Proof.
  intros H10 H11 H12 H13 H14. unfold LowerPipeline.arg_regs_contain.
  assert (E : List.firstn (List.length [a; b; c; d; e]) (reg_class.all reg_class.arg) = [10; 11; 12; 13; 14]) by reflexivity.
  rewrite E. unfold map.getmany_of_list. cbn.
  assert (G10 : @map.get Z (Zmod 4294967296) regs32 regs 10 = Some a) by exact H10.
  assert (G11 : @map.get Z (Zmod 4294967296) regs32 regs 11 = Some b) by exact H11.
  assert (G12 : @map.get Z (Zmod 4294967296) regs32 regs 12 = Some c) by exact H12.
  assert (G13 : @map.get Z (Zmod 4294967296) regs32 regs 13 = Some d) by exact H13.
  assert (G14 : @map.get Z (Zmod 4294967296) regs32 regs 14 = Some e) by exact H14.
  rewrite G10, G11, G12, G13, G14. reflexivity.
Qed.

Lemma kc_bytes (ks' : list (bits 32 * bits 32)) : List.length ks' = 80%nat -> List.length (kbytes ks') = 640%nat.
Proof. exact (length_kbytes ks'). Qed.

Local Arguments Boot0.KC : simpl never. Local Arguments Boot0.CRED : simpl never. Local Arguments Boot0.TAB : simpl never.
Local Arguments Boot0.CST : simpl never. Local Arguments Boot0.PBUF : simpl never. Local Arguments Boot0.PS : simpl never.
Local Arguments Boot0.PW : simpl never.
Local Arguments P_FUNCS : simpl never.
Local Arguments JOFF : simpl never.
Local Arguments A : simpl never.
Local Arguments addr_of : simpl never.

Theorem s_call_ok (m0 : mem32) (x0 : @XAddrs 32) (HC : CodeF m0 x0) (regs : regs32) log k (sg0 : seg) (l : list seg)
  (s0 : MRM) (sl sh : bits 32) (mH0 : mem32) (Rd Rexec0 : mem32 -> Prop) (Rb Ab Mb Sb : list byte) :
  let L := sg0 :: l in let n := Z.of_nat (List.length L) in
  Present m0 16384 32768 ->
  (forall a, Boot0.KC <= a < Boot0.KC + 640 -> exists b, map.get m0 (W a) = Some b) ->
  (forall a, Boot0.CRED <= a < Boot0.CRED + 96 -> exists b, map.get m0 (W a) = Some b) ->
  Memory.load_Z m0 (W Boot0.TAB) 4 = Some n ->
  (forall a, Boot0.TAB <= a < Boot0.TAB + 4 + 8 * n -> exists b, map.get m0 (W a) = Some b) ->
  TabAt m0 (Boot0.TAB + 4) L -> SegsOK m0 (Boot0.PBUF + 64 + 4 + 8 * n) L ->
  Boot0.PBUF + 64 + 4 + 8 * n <= 32768 ->
  getMachine s0 = SM regs (Boot0.addr_of 0) m0 x0 log k ->
  MOK P_FUNCS sl sh mH0 Rd (REXEC Rexec0) s0 ->
  sh = W 32768 ->
  (forall a, footpr (program RV32IM P_FUNCS Ed25519J5Size.instrs_of * REXEC Rexec0)%sep a -> ~ (16384 <= Zmod.unsigned a < 32768)) ->
  VerifyPre mH0 (W Boot0.PBUF) (W (64 + (4 + 8 * n) + sumlen L)) (W Boot0.PS) (W Boot0.CST) (W Boot0.PW) Rb Ab Mb Sb ->
  (exists ks', List.length ks' = 80%nat /\ Sha512Sched.vals ks' = Sha512.K /\ bytesZ m0 Boot0.KC 640 = List.map Some (kbytes ks')) ->
  exists regs' m' x' k' cnt mH' Rb' Ab' Mb' Sb',
    Boot0Safe.steps RM stepf cnt (SM regs (Boot0.addr_of 0) m0 x0 log k) = Some (SM regs' (Boot0.addr_of 60) m' x' log k') /\
    let sc := mkMetricRiscvMachine (SM regs' (Boot0.addr_of 60) m' x' log k') (getMetrics s0) in
    MOK P_FUNCS sl sh mH' Rd (REXEC Rexec0) sc /\
    FetchI (getMachine sc) 60 (I_ (Jal RegisterNames.ra JOFF)) /\
    getPc (getMachine sc) = A 60 /\ getTrace (getMachine sc) = Some k' /\
    LowerPipeline.arg_regs_contain (getRegs (getMachine sc)) [W Boot0.PBUF; W (64 + (4 + 8 * n) + sumlen L); W Boot0.PS; W Boot0.CST; W Boot0.PW] /\
    VerifyPre mH' (W Boot0.PBUF) (W (64 + (4 + 8 * n) + sumlen L)) (W Boot0.PS) (W Boot0.CST) (W Boot0.PW) Rb' Ab' Mb' Sb' /\
    bytesZ m' Boot0.PBUF (64 + (4 + 8 * n) + sumlen L) = List.map Some (Rb' ++ Ab' ++ Mb') /\
    bytesZ m' Boot0.PS 32 = List.map Some Sb' /\
    bytesZ m' Boot0.PBUF (64 + (4 + 8 * n) + sumlen L) =
      bytesZ m0 Boot0.CRED 64 ++ (bytesZ m0 Boot0.TAB (4 + 8 * n) ++ concat (List.map (fun p : Z * Z => bytesZ m0 (fst p) (snd p)) L)) /\
    bytesZ m' Boot0.PS 32 = bytesZ m0 (Boot0.CRED + 64) 32.
Proof.
  intros L n HP HK HR Hld HT HTab HO Hd4 Hs0 Hmok Hsh Hfoot Hpre (ks' & Hk1 & Hk2 & Hk3).
  pose proof PBUF_val as PV. pose proof PS_val as SV. pose proof PW_val as WV. pose proof CST_val as CV.
  assert (Hn1 : 1 <= n) by (subst n L; cbn [List.length]; lia).
  destruct (boot0_run m0 x0 HC regs log k sg0 l HP HK HR Hld HT HTab HO Hd4)
    as (regs' & m' & x' & k' & cnt & Hst & G2 & G10 & G11 & G12 & G13 & G14 & Hstab & Hpres & Bb & Bs & Bk & m1 & m2 & m3 & m4 & Hch).
  pose proof (sumlen_nn m0 L _ HO) as Hsn.
  pose proof (sumlen_hi m0 L _ HO ltac:(lia)) as Hsh2.
  pose proof (chain_ptwise m0 m1 m2 m3 m4 m' n L ltac:(lia) Hch HO) as Hptw.
  pose proof (kc_bytes ks' Hk1) as Hkl.
  assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
  (* octets de m' *)
  destruct (bytesN_present m' (Z.to_nat (64 + (4 + 8 * n) + sumlen L)) Boot0.PBUF) as (Ball & HBl & HBe).
  { intros i Hi. apply Hpres; lia. }
  destruct (bytesN_present m' 32 Boot0.PS) as (Sb' & HSl & HSe).
  { intros i Hi. apply Hpres; lia. }
  assert (Hkk : bytesN m' (Boot0.PW + 1968) (Z.to_nat 640) = List.map Some (kbytes ks')).
  { unfold bytesZ in Bk, Hk3. rewrite Bk. exact Hk3. }
  (* découpage de Ball *)
  pose proof (VerifyPre_info _ _ _ _ _ _ _ _ _ _ Hpre) as (Hl1 & Hl2 & Hl3 & Hl4).
  rewrite W_unsigned in Hl4 by lia.
  rewrite !List.length_app, Hl1, Hl2 in Hl4.
  set (Rb' := List.firstn 32 Ball). set (Ab' := List.firstn 32 (List.skipn 32 Ball)). set (Mb' := List.skipn 64 Ball).
  assert (HBlz : Z.of_nat (List.length Ball) = 64 + (4 + 8 * n) + sumlen L) by (rewrite HBl; lia).
  assert (Hcat : Rb' ++ Ab' ++ Mb' = Ball).
  { subst Rb' Ab' Mb'. replace (List.skipn 64 Ball) with (List.skipn 32 (List.skipn 32 Ball)) by (rewrite List.skipn_skipn; reflexivity).
    rewrite List.firstn_skipn. rewrite List.firstn_skipn. reflexivity. }
  assert (HL1 : List.length Rb' = 32%nat) by (subst Rb'; rewrite List.length_firstn; lia).
  assert (HL2 : List.length Ab' = 32%nat) by (subst Ab'; rewrite List.length_firstn, List.length_skipn; lia).
  assert (HL4 : List.length Mb' = List.length Mb) by (subst Mb'; rewrite List.length_skipn; lia).
  (* m' = trois putmany *)
  assert (Hm'eq : m' = map.putmany (map.putmany (map.putmany m0 (map.of_list_word_at (W Boot0.PBUF) Ball))
                          (map.of_list_word_at (W Boot0.PS) Sb')) (map.of_list_word_at (W (16384 + 1968)) (kbytes ks'))).
  { apply split3; try lia.
    - intros a Ha H1 H2 H3. apply Hptw; lia.
    - intros i Hi. apply (bytesN_nth m' _ _ Ball HBe). lia.
    - intros i Hi. apply (bytesN_nth m' _ _ Sb' HSe). lia.
    - intros i Hi. replace (16384 + 1968 + i) with (Boot0.PW + 1968 + i) by lia.
      apply (bytesN_nth m' _ _ _ Hkk). lia. }
  (* mémoire initiale : partage *)
  unfold MOK, LowerPipeline.machine_ok in Hmok. rewrite Hs0 in Hmok.
  destruct Hmok as (Hsep & Hxs & Hpc & Hnpc & Hri & Hsp & Hval).
  cbn [getMem getXAddrs getRegs getPc getNextPc SM] in Hsep, Hxs, Hri, Hsp.
  destruct Hsep as (mO & mHx & Hspl & HA & HeqH). subst mHx.
  destruct (VerifyPre_swap mH0 m0 mO (W Boot0.PBUF) (W (64 + (4 + 8 * n) + sumlen L)) (W Boot0.PS) (W Boot0.CST) (W Boot0.PW)
              Rb Ab Mb Sb Rb' Ab' Mb' Sb' ks' Hpre Hspl HL1 HL2 HSl HL4 Hk1 Hk2) as (mH' & Hpre' & Hspl').
  assert (Hpw : Zmod.add (W Boot0.PW) (bits.of_Z 32 1968) = W (16384 + 1968)) by (rewrite WV; exact (W_add 16384 1968)).
  rewrite Hcat, Hpw in Hspl'.
  assert (Hspl2 : map.split m' mO mH') by (rewrite Hm'eq; exact Hspl').
  exists regs', m', x', k', cnt, mH', Rb', Ab', Mb', Sb'.
  refine (conj Hst _). cbv zeta.
  assert (Hcode : CodeF m' x') by exact (CodeF_stable m0 m' x0 x' Hstab HC).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hpre' (conj _ (conj _ (conj _ _))))))))).
  - unfold MOK, LowerPipeline.machine_ok. cbn [getMachine getMetrics getMem getXAddrs getRegs getPc getNextPc SM].
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
    + exists mO, mH'. exact (conj Hspl2 (conj HA eq_refl)).
    + intros a Ha. pose proof (Hxs a Ha) as Hx. unfold PropSet.of_list in Hx |- *.
      apply isXAddr1B_iff. apply isXAddr1B_iff in Hx.
      pose proof (Hfoot a Ha) as Hn. pose proof (Zmod.unsigned_range a) as Rg.
      pose proof ((proj2 Hstab) (Zmod.unsigned a) ltac:(lia) Hn) as E.
      replace (W (Zmod.unsigned a)) with a in E by (unfold W; rewrite Zmod.of_Z_unsigned; reflexivity).
      rewrite E. exact Hx.
    + pose proof (A_unsigned 60 ltac:(lia)) as H60.
      change (Zmod.unsigned (A 60) mod 4 = 0). rewrite H60. vm_compute. reflexivity.
    + reflexivity.
    + exact (steps_regs cnt _ _ Hst Hri).
    + rewrite Hsh. exact G2.
    + exact I.
  - unfold FetchI. cbn [getMachine getMem getXAddrs].
    exact (Hcode 60%nat _ (proj1 Boot0.boot0_indices)).
  - reflexivity.
  - reflexivity.
  - cbn [getMachine getRegs]. apply arc5; assumption.
  - unfold bytesZ. rewrite Hcat. exact HBe.
  - unfold bytesZ. exact HSe.
  - replace (64 + (4 + 8 * n) + sumlen L) with (64 + ((4 + 8 * n) + sumlen L)) by lia. exact Bb.
  - exact Bs.
Qed.
Print Assumptions s_call_ok.
