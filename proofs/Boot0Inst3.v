(** Jalon 6a (iii), suite de [Boot0Inst] : boucle externe de [boot0] (instructions 42-51). *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties coqutil.Word.Properties.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require compiler.FlatToRiscvCommon.
From AizelinSBProofs Require Import Boot0Isa Boot0Steps Boot0Loop Boot0Copy Boot0Inst Boot0Inst2.
From AizelinSBProofs Require Boot0.
Import Boot0 (hi20, lo12, LUI, ADDLO, sp, t0, t1, t2, KC).
Open Scope Z_scope.
Local Existing Instance Boot0Copy.mem32.
Local Existing Instance Boot0Copy.mem32_ok.
Local Existing Instance Boot0Copy.regs32.
Local Existing Instance Boot0Copy.regs32_ok.
Local Instance RV32I_bitwidth: FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.
Import riscv.Platform.RiscvMachine.

Local Arguments Memory.load_Z : simpl never.
Local Arguments Memory.store_bytes : simpl never.

Local Arguments Memory.load_Z : simpl never.
Local Arguments Memory.store_bytes : simpl never.
Local Arguments W : simpl never.
Local Arguments map.put : simpl never. Local Arguments map.get : simpl never.
Ltac neq := unfold Boot0.x0, Boot0.ra, Boot0.sp, Boot0.t0, Boot0.t1, Boot0.t2, Boot0.a0, Boot0.a1, Boot0.a2, Boot0.a3, Boot0.a4, Boot0.t3, Boot0.t4, Boot0.t5, Boot0.t6; lia.
Tactic Notation "gp" := repeat (rewrite map.get_put_same || (rewrite map.get_put_diff by neq)).

Lemma stageAdd_regs (regs : regs32) a b : map.get regs 28 = Some (W a) -> map.get regs 30 = Some (W b) ->
  exists regs', sexec (slice 44 1) regs = Some regs' /\
    map.get regs' 30 = Some (W (a + b)) /\ forall r, r <> 30 -> map.get regs' r = map.get regs r.
Proof.
  intros G28 G30.
  assert (Hs : slice 44 1 = [I_ (Add Boot0.t5 Boot0.t3 Boot0.t5)]) by (vm_compute; reflexivity).
  rewrite Hs.
  assert (G28' : map.get regs Boot0.t3 = Some (W a)) by exact G28.
  assert (G30' : map.get regs Boot0.t5 = Some (W b)) by exact G30.
  eexists; split.
  { cbn [sexec sx1]; cbn. setoid_rewrite G28'. setoid_rewrite G30'. reflexivity. }
  refine (conj _ _).
  - gp. rewrite W_add. reflexivity.
  - intros r H. gp. reflexivity.
Qed.

Lemma stageAddi_regs (regs : regs32) p : map.get regs 5 = Some (W p) ->
  exists regs', sexec (slice 50 1) regs = Some regs' /\
    map.get regs' 5 = Some (W (p + 8)) /\ forall r, r <> 5 -> map.get regs' r = map.get regs r.
Proof.
  intros G5.
  assert (Hs : slice 50 1 = [I_ (Addi Boot0.t0 Boot0.t0 8)]) by (vm_compute; reflexivity).
  rewrite Hs.
  assert (G5' : map.get regs Boot0.t0 = Some (W p)) by exact G5.
  eexists; split.
  { cbn [sexec sx1]; cbn. setoid_rewrite G5'. reflexivity. }
  refine (conj _ _).
  - gp. rewrite W_add. reflexivity.
  - intros r H. gp. reflexivity.
Qed.


Lemma n43 : nth_error Boot0.boot0_prog (Z.to_nat 43) = Some (I_ (Lw 30 5 4)). Proof. vm_compute. reflexivity. Qed.
Lemma n51 : nth_error Boot0.boot0_prog (Z.to_nat 51) = Some (I_ (Bne 5 7 (-36))). Proof. vm_compute. reflexivity. Qed.
Lemma F43 (m : mem32) x (HCm : CodeF m x) : FetchAt m x (W (Boot0.addr_of 43)) (I_ (Lw 30 5 4)).
Proof. exact (CF m x HCm 43 _ (proj1 (Z.leb_le 0 43) eq_refl) n43). Qed.
Lemma F51 (m : mem32) x (HCm : CodeF m x) : FetchAt m x (W (Boot0.addr_of 51)) (I_ (Bne 5 7 (-36))).
Proof. exact (CF m x HCm 51 _ (proj1 (Z.leb_le 0 51) eq_refl) n51). Qed.

(** Une itération de la boucle externe jusqu'au [bne] exclu (instructions 42-50). *)
Lemma outer_core (m0 : mem32) (x0 : @XAddrs 32) (HC : CodeF m0 x0) (m : mem32) (x : @XAddrs 32) (regs : regs32) log k
  (p d e lo len q : Z) :
  32768 <= p -> p + 8 <= 2 ^ 32 ->
  Stable m0 m x0 x 16384 32768 -> Present m 16384 32768 ->
  Memory.load_Z m0 (W p) 4 = Some lo -> Memory.load_Z m0 (W (p + 4)) 4 = Some len ->
  0 <= lo -> 0 < len -> len = 4 * q -> lo + len < 2 ^ 32 -> (lo + len <= 16384 \/ 32768 <= lo) ->
  16384 <= d -> d + len <= 32768 ->
  (forall a, lo <= a < lo + len -> exists b, map.get m0 (W a) = Some b) ->
  map.get regs 5 = Some (W p) -> map.get regs 6 = Some (W d) ->
  exists regs' m' x' k',
    Boot0Safe.steps RM stepf (1 + (1 + (1 + (5 * Datatypes.S (Z.to_nat (q - 1)) + 1)))) (SM regs (Boot0.addr_of 42) m x log k) =
      Some (SM regs' (Boot0.addr_of 51) m' x' log k') /\
    map.get regs' 5 = Some (W (p + 8)) /\ map.get regs' 6 = Some (W (d + len)) /\
    (forall r, r <> 5 -> r <> 6 -> r <> 28 -> r <> 30 -> r <> 31 -> map.get regs' r = map.get regs r) /\
    CopyProp m m' lo d (q) /\ Stable m0 m' x0 x' 16384 32768 /\ Present m' 16384 32768.
Proof.
  intros Hp1 Hp2 HS HP Hl1 Hl2 Hlo Hlen Hm4 Hhi Hz Hd1 Hd2 Hsrc G5 G6.
  assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
  assert (HCm : CodeF m x) by exact (CodeF_stable m0 m x0 x HS HC).
  assert (Hn' : Z.of_nat (Z.to_nat (q - 1)) = q - 1) by (apply Z2Nat.id; lia).
  (* lw t3, 0(t0) *)
  assert (Hl1' : Memory.load_Z m (Zmod.add (W p) (W 0)) 4 = Some lo).
  { rewrite W_add, Z.add_0_r. exact (eq_trans (load_stable m0 m x0 x 16384 32768 p HS ltac:(lia) ltac:(lia) (or_intror Hp1)) Hl1). }
  destruct (sm_lw regs (Boot0.addr_of 42) m x log k 28 5 (W p) lo (CF m x HCm 42 _ ltac:(lia) ltac:(vm_compute; reflexivity))
     ltac:(lia) ltac:(lia) G5 Hl1') as (k1 & E1).
  (* lw t5, 4(t0) *)
  assert (HT4 : 32768 <= p + 4) by lia.
  assert (Hl2' : Memory.load_Z m (Zmod.add (W p) (W 4)) 4 = Some len).
  { rewrite W_add. exact (eq_trans (load_stable m0 m x0 x 16384 32768 (p + 4) HS ltac:(lia) ltac:(lia) (or_intror HT4)) Hl2). }
  pose (regs1 := map.put regs 28 (W lo)).
  assert (G5a : map.get regs1 5 = Some (W p)) by (unfold regs1; rewrite map.get_put_diff by lia; exact G5).
  replace (Boot0.addr_of 42 + 4) with (Boot0.addr_of 43) in E1 by (unfold Boot0.addr_of; lia).
  destruct (sm_lw4 regs1 (Boot0.addr_of 43) m x log k1 30 5 (W p) len (F43 m x HCm) ltac:(lia) ltac:(lia) G5a Hl2') as (k2 & E2).
  pose (regs2 := map.put regs1 30 (W len)).
  replace (Boot0.addr_of 43 + 4) with (Boot0.addr_of (Z.of_nat 44)) in E2 by (unfold Boot0.addr_of; lia).
  assert (G28 : map.get regs2 28 = Some (W lo)) by (unfold regs2; rewrite map.get_put_diff by lia; unfold regs1; rewrite map.get_put_same; reflexivity).
  assert (G30 : map.get regs2 30 = Some (W len)) by (unfold regs2; rewrite map.get_put_same; reflexivity).
  destruct (stage_go (fun r => map.get r 30 = Some (W (lo + len)) /\ forall q, q <> 30 -> map.get r q = map.get regs2 q)
     m x 44 1 regs2 log k2 HCm ltac:(vm_compute; reflexivity) (stageAdd_regs regs2 lo len G28 G30)) as (regs3 & k3 & E3 & G30b & Fr3).
  change (Z.of_nat (44 + 1)) with 45 in E3. change (Z.of_nat 44) with 44 in E3.
  assert (G28c : map.get regs3 28 = Some (W lo)) by (rewrite Fr3 by lia; exact G28).
  assert (G6c : map.get regs3 6 = Some (W d)).
  { rewrite Fr3 by lia. unfold regs2, regs1. rewrite !map.get_put_diff by lia. exact G6. }
  destruct (copy_loop m0 x0 HC 45 28 6 31 28 30 log (Z.to_nat (q - 1)) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
      regs3 m x k3 lo d lo (lo + len) (or_introl (conj eq_refl eq_refl))
      ltac:(lia) ltac:(rewrite Hn'; lia) ltac:(rewrite Hn'; lia) ltac:(lia) ltac:(rewrite Hn'; lia)
      G28c G6c G30b ltac:(lia) ltac:(lia) ltac:(rewrite Hn'; lia) HS HP
      ltac:(intros a Ha; apply Hsrc; rewrite Hn' in Ha; lia))
    as (regs4 & m' & x' & k4 & E4 & R & C & S & P).
  destruct R as (w & A28 & A6 & Aw & Fr4).
  assert (G5d : map.get regs4 5 = Some (W p)).
  { rewrite Fr4 by lia. rewrite Fr3 by lia. unfold regs2, regs1. rewrite !map.get_put_diff by lia. exact G5. }
  change (Z.of_nat (45 + 5)) with 50 in E4. change (Z.of_nat 45) with 45 in E4.
  destruct (stage_go (fun r => map.get r 5 = Some (W (p + 8)) /\ forall q, q <> 5 -> map.get r q = map.get regs4 q)
     m' x' 50 1 regs4 log k4 (CodeF_stable m0 m' x0 x' S HC) ltac:(vm_compute; reflexivity) (stageAddi_regs regs4 p G5d)) as (regs5 & k5 & E5 & G5e & Fr5).
  change (Z.of_nat (50 + 1)) with 51 in E5. change (Z.of_nat 50) with 50 in E5.
  exists regs5, m', x', k5.
  replace (Z.of_nat (Z.to_nat (q - 1)) + 1) with (q) in C by (rewrite Hn'; lia).
  replace (lo + 4 * (Z.of_nat (Z.to_nat (q - 1)) + 1)) with (lo + len) in A28 by (rewrite Hn'; lia).
  replace (d + 4 * (Z.of_nat (Z.to_nat (q - 1)) + 1)) with (d + len) in A6 by (rewrite Hn'; lia).
  refine (conj _ (conj G5e (conj _ (conj _ (conj C (conj S P)))))).
  - unfold regs1 in E2. change (Z.of_nat 44) with 44 in E2. unfold regs2, regs1 in E3.
    rewrite (Boot0Safe.steps_plus RM stepf 1), (steps_one _ _ E1).
    rewrite (Boot0Safe.steps_plus RM stepf 1), (steps_one _ _ E2).
    rewrite (Boot0Safe.steps_plus RM stepf 1), E3.
    rewrite (Boot0Safe.steps_plus RM stepf (5 * Datatypes.S (Z.to_nat (q - 1)))), E4. exact E5.
  - rewrite Fr5 by lia. exact A6.
  - intros r H5 H6 H28 H30 H31. rewrite Fr5 by assumption. rewrite Fr4 by assumption. rewrite Fr3 by assumption.
    unfold regs2, regs1. rewrite !map.get_put_diff by lia. reflexivity.
Qed.
Print Assumptions outer_core.

Section Step.
  Context (m0 : mem32) (x0 : @XAddrs 32) (HC : CodeF m0 x0) (m : mem32) (x : @XAddrs 32) (regs : regs32) (log : list LogItem) (k : list LeakageEvent)
    (p d e lo len q : Z).
  Hypotheses (Hp1 : 32768 <= p) (Hp2 : p + 8 < 2 ^ 32) (HS : Stable m0 m x0 x 16384 32768) (HP : Present m 16384 32768)
    (Hl1 : Memory.load_Z m0 (W p) 4 = Some lo) (Hl2 : Memory.load_Z m0 (W (p + 4)) 4 = Some len)
    (Hlo : 0 <= lo) (Hlen : 0 < len) (Hm4 : len = 4 * q) (Hhi : lo + len < 2 ^ 32) (Hz : lo + len <= 16384 \/ 32768 <= lo)
    (Hd1 : 16384 <= d) (Hd2 : d + len <= 32768) (Hsrc : forall a, lo <= a < lo + len -> exists b, map.get m0 (W a) = Some b)
    (G5 : map.get regs 5 = Some (W p)) (G6 : map.get regs 6 = Some (W d)) (G7 : map.get regs 7 = Some (W e)) (He : 0 <= e < 2 ^ 32).

  Lemma outer_step_exit : p + 8 = e ->
    exists regs' m' x' k' cnt,
      Boot0Safe.steps RM stepf cnt (SM regs (Boot0.addr_of 42) m x log k) = Some (SM regs' (Boot0.addr_of 52) m' x' log k') /\
      map.get regs' 5 = Some (W (p + 8)) /\ map.get regs' 6 = Some (W (d + len)) /\ map.get regs' 7 = Some (W e) /\
      (forall r, r <> 5 -> r <> 6 -> r <> 28 -> r <> 30 -> r <> 31 -> map.get regs' r = map.get regs r) /\
      CopyProp m m' lo d (q) /\ Stable m0 m' x0 x' 16384 32768 /\ Present m' 16384 32768.
  Proof.
    intros Hend.
    destruct (outer_core m0 x0 HC m x regs log k p d e lo len q Hp1 ltac:(lia) HS HP Hl1 Hl2 Hlo Hlen Hm4 Hhi Hz Hd1 Hd2 Hsrc G5 G6)
      as (regs5 & m' & x' & k5 & E & A5 & A6 & Fr & C & S & P).
    assert (G7' : map.get regs5 7 = Some (W e)) by (rewrite Fr by lia; exact G7).
    assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
    assert (Heq : Zmod.eqb (W (p + 8)) (W e) = true) by (rewrite W_eqb by lia; apply Z.eqb_eq; lia).
    destruct (sm_bne_eq regs5 (Boot0.addr_of 51) m' x' log k5 5 7 (-36) (W (p + 8)) (W e)
      (F51 m' x' (CodeF_stable m0 m' x0 x' S HC)) ltac:(lia) ltac:(lia) A5 G7' Heq) as (k6 & E6).
    replace (Boot0.addr_of 51 + 4) with (Boot0.addr_of 52) in E6 by (unfold Boot0.addr_of; lia).
    exists regs5, m', x', k6, ((1 + (1 + (1 + (5 * Datatypes.S (Z.to_nat (q - 1)) + 1)))) + 1)%nat.
    refine (conj _ (conj A5 (conj A6 (conj G7' (conj Fr (conj C (conj S P))))))).
    rewrite (Boot0Safe.steps_plus RM stepf (1 + (1 + (1 + (5 * Datatypes.S (Z.to_nat (q - 1)) + 1)))) 1), E, (steps_one _ _ E6). reflexivity.
  Qed.

  Lemma outer_step_loop : p + 8 <> e ->
    exists regs' m' x' k' cnt,
      Boot0Safe.steps RM stepf cnt (SM regs (Boot0.addr_of 42) m x log k) = Some (SM regs' (Boot0.addr_of 42) m' x' log k') /\
      map.get regs' 5 = Some (W (p + 8)) /\ map.get regs' 6 = Some (W (d + len)) /\ map.get regs' 7 = Some (W e) /\
      (forall r, r <> 5 -> r <> 6 -> r <> 28 -> r <> 30 -> r <> 31 -> map.get regs' r = map.get regs r) /\
      CopyProp m m' lo d (q) /\ Stable m0 m' x0 x' 16384 32768 /\ Present m' 16384 32768.
  Proof.
    intros Hne.
    destruct (outer_core m0 x0 HC m x regs log k p d e lo len q Hp1 ltac:(lia) HS HP Hl1 Hl2 Hlo Hlen Hm4 Hhi Hz Hd1 Hd2 Hsrc G5 G6)
      as (regs5 & m' & x' & k5 & E & A5 & A6 & Fr & C & S & P).
    assert (G7' : map.get regs5 7 = Some (W e)) by (rewrite Fr by lia; exact G7).
    assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
    assert (Heq : Zmod.eqb (W (p + 8)) (W e) = false) by (rewrite W_eqb by lia; apply Z.eqb_neq; lia).
    destruct (sm_bne_ne regs5 (Boot0.addr_of 51) m' x' log k5 5 7 (-36) (W (p + 8)) (W e)
      (F51 m' x' (CodeF_stable m0 m' x0 x' S HC)) ltac:(lia) ltac:(lia) A5 G7' Heq
      ltac:(vm_compute; reflexivity)) as (k6 & E6).
    replace (Boot0.addr_of 51 + -36) with (Boot0.addr_of 42) in E6 by (unfold Boot0.addr_of; lia).
    exists regs5, m', x', k6, ((1 + (1 + (1 + (5 * Datatypes.S (Z.to_nat (q - 1)) + 1)))) + 1)%nat.
    refine (conj _ (conj A5 (conj A6 (conj G7' (conj Fr (conj C (conj S P))))))).
    rewrite (Boot0Safe.steps_plus RM stepf (1 + (1 + (1 + (5 * Datatypes.S (Z.to_nat (q - 1)) + 1)))) 1), E, (steps_one _ _ E6). reflexivity.
  Qed.
End Step.

(** * Récurrence sur les segments *)
Notation seg := (Z * Z)%type.

Fixpoint TabAt (m0 : mem32) (p : Z) (l : list seg) : Prop :=
  match l with [] => True | (lo, len) :: r =>
    Memory.load_Z m0 (W p) 4 = Some lo /\ Memory.load_Z m0 (W (p + 4)) 4 = Some len /\ TabAt m0 (p + 8) r end.

Fixpoint SegsOK (m0 : mem32) (d : Z) (l : list seg) : Prop :=
  match l with [] => True | (lo, len) :: r =>
    0 <= lo /\ 0 < len /\ len mod 4 = 0 /\ lo + len < 2 ^ 32 /\ (lo + len <= 16384 \/ 32768 <= lo) /\
    16384 <= d /\ d + len <= 32768 /\ (forall a, lo <= a < lo + len -> exists b, map.get m0 (W a) = Some b) /\
    SegsOK m0 (d + len) r end.

Fixpoint sumlen (l : list seg) : Z := match l with [] => 0 | (_, len) :: r => len + sumlen r end.

Fixpoint CopyS (m m' : mem32) (d : Z) (l : list seg) : Prop :=
  match l with [] => m' = m | (lo, len) :: r => exists m1, CopyProp m m1 lo d (len / 4) /\ CopyS m1 m' (d + len) r end.

Lemma outer_run (m0 : mem32) (x0 : @XAddrs 32) (HC : CodeF m0 x0) (l : list seg) :
  forall (s0 : seg) (m : mem32) (x : @XAddrs 32) (regs : regs32) log k (p d : Z),
  32768 <= p -> p + 8 * Z.of_nat (length (s0 :: l)) < 2 ^ 32 ->
  Stable m0 m x0 x 16384 32768 -> Present m 16384 32768 -> TabAt m0 p (s0 :: l) -> SegsOK m0 d (s0 :: l) ->
  map.get regs 5 = Some (W p) -> map.get regs 6 = Some (W d) -> map.get regs 7 = Some (W (p + 8 * Z.of_nat (length (s0 :: l)))) ->
  exists regs' m' x' k' cnt,
    Boot0Safe.steps RM stepf cnt (SM regs (Boot0.addr_of 42) m x log k) = Some (SM regs' (Boot0.addr_of 52) m' x' log k') /\
    map.get regs' 5 = Some (W (p + 8 * Z.of_nat (length (s0 :: l)))) /\ map.get regs' 6 = Some (W (d + sumlen (s0 :: l))) /\
    map.get regs' 7 = Some (W (p + 8 * Z.of_nat (length (s0 :: l)))) /\
    (forall r, r <> 5 -> r <> 6 -> r <> 28 -> r <> 30 -> r <> 31 -> map.get regs' r = map.get regs r) /\
    CopyS m m' d (s0 :: l) /\ Stable m0 m' x0 x' 16384 32768 /\ Present m' 16384 32768.
Proof.
  induction l as [|s1 l IH]; intros (lo, len) m x regs log k p d Hp1 Hp2 HS HP HT HO G5 G6 G7.
  - cbn [length] in *. change (Z.of_nat 1) with 1 in *.
    destruct HT as (Hl1 & Hl2 & _). destruct HO as (Hlo & Hlen & Hm4 & Hhi & Hz & Hd1 & Hd2 & Hsrc & _).
    destruct (outer_step_exit m0 x0 HC m x regs log k p d (p + 8 * 1) lo len (len / 4) ltac:(lia) ltac:(lia) HS HP Hl1 Hl2 Hlo Hlen ltac:(lia) Hhi Hz Hd1 Hd2 Hsrc
      G5 G6 G7 ltac:(lia) ltac:(lia)) as (regs' & m' & x' & k' & cnt & E & A5 & A6 & A7 & Fr & C & S & P).
    exists regs', m', x', k', cnt. cbn [sumlen CopyS length]. change (Z.of_nat 1) with 1.
    refine (conj E (conj _ (conj _ (conj _ (conj Fr (conj _ (conj S P))))))).
    + replace (p + 8 * 1) with (p + 8) by lia. exact A5.
    + replace (d + (len + 0)) with (d + len) by lia. exact A6.
    + exact A7.
    + exists m'. split; [exact C | reflexivity].
  - destruct s1 as (lo1, len1).
    destruct HT as (Hl1 & Hl2 & HT1). destruct HO as (Hlo & Hlen & Hm4 & Hhi & Hz & Hd1 & Hd2 & Hsrc & HO1).
    assert (Hq1 : Z.of_nat (length ((lo1, len1) :: l)) = Z.of_nat (length l) + 1) by (rewrite length_cons, Nat2Z.inj_succ, Z.add_1_r; reflexivity).
    assert (Hq2 : Z.of_nat (length ((lo, len) :: (lo1, len1) :: l)) = Z.of_nat (length l) + 2) by (rewrite length_cons, Nat2Z.inj_succ, Hq1, <- Z.add_1_r, <- Z.add_assoc; reflexivity).
    assert (HL0 : 0 <= Z.of_nat (length l)) by lia.
    rewrite Hq2 in Hp2, G7.
    assert (Hb : 0 <= 2 ^ 32) by (apply Z.pow_nonneg; lia).
    destruct (outer_step_loop m0 x0 HC m x regs log k p d (p + 8 * ((Z.of_nat (length l)) + 2)) lo len (len / 4) ltac:(lia) ltac:(lia) HS HP Hl1 Hl2 Hlo Hlen ltac:(lia) Hhi Hz Hd1 Hd2 Hsrc
      G5 G6 G7 ltac:(lia) ltac:(lia)) as (regs1 & m1 & x1 & k1 & cnt1 & E1 & A5 & A6 & A7 & Fr1 & C1 & S1 & P1).
    destruct (IH (lo1, len1) m1 x1 regs1 log k1 (p + 8) (d + len) ltac:(lia) ltac:(rewrite Hq1; lia) S1 P1 HT1 HO1 A5 A6
       ltac:(rewrite A7, Hq1; f_equal; f_equal; lia))
      as (regs' & m' & x' & k' & cnt2 & E2 & B5 & B6 & B7 & Fr2 & C2 & S2 & P2).
    rewrite Hq1 in B5, B7. cbn [sumlen] in *.
    exists regs', m', x', k', (cnt1 + cnt2)%nat.
    rewrite Hq2.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj S2 P2))))))).
    + rewrite (Boot0Safe.steps_plus RM stepf cnt1 cnt2), E1. exact E2.
    + replace (p + 8 * ((Z.of_nat (length l)) + 2)) with (p + 8 + 8 * ((Z.of_nat (length l)) + 1)) by lia. exact B5.
    + replace (d + (len + (len1 + sumlen l))) with (d + len + (len1 + sumlen l)) by lia. exact B6.
    + replace (p + 8 * ((Z.of_nat (length l)) + 2)) with (p + 8 + 8 * ((Z.of_nat (length l)) + 1)) by lia. exact B7.
    + intros r H5 H6 H28 H30 H31. rewrite Fr2 by assumption. apply Fr1; assumption.
    + cbn [CopyS]. exists m1. split; [exact C1 | exact C2].
Qed.
Print Assumptions outer_run.
