(** Jalon 6a (iii), suite de [Boot0Inst] : segment table de [boot0] (instructions 29-39). *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties coqutil.Word.Properties.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require compiler.FlatToRiscvCommon.
From AizelinSBProofs Require Import Boot0Isa Boot0Steps Boot0Loop Boot0Copy Boot0Inst.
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

Lemma W_slu a sh : 0 <= sh -> Zmod.slu (W a) sh = W (a * 2 ^ sh).
Proof.
  intros H. unfold Zmod.slu, W. rewrite Z.shiftl_mul_pow2 by exact H.
  rewrite Zmod.unsigned_of_Z. rewrite <- (Zmod.of_Z_mod (a * 2 ^ sh)), <- (Zmod.of_Z_mod ((a mod 2 ^ 32) * 2 ^ sh)).
  rewrite Z.mul_mod_idemp_l by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

Ltac neq := unfold Boot0.x0, Boot0.ra, Boot0.sp, Boot0.t0, Boot0.t1, Boot0.t2, Boot0.a0, Boot0.a1, Boot0.a2, Boot0.a3, Boot0.a4, Boot0.t3, Boot0.t4, Boot0.t5, Boot0.t6; lia.
Tactic Notation "gp" := repeat (rewrite map.get_put_same || (rewrite map.get_put_diff by neq)).

(** [lw rd, 4(rs)] *)
Lemma step_lw4_s regs pc npc (mem : mem32) xa log k rd rs (v : bits 32) w :
  FetchAt mem xa pc (I_ (Lw rd rs 4)) -> 0 < rs < 32 -> 0 < rd < 32 ->
  map.get regs rs = Some v -> Memory.load_Z mem (Zmod.add v (Zmod.of_Z 4294967296 4)) 4 = Some w ->
  exists k', stepf (mkRiscvMachine regs pc npc mem xa log (Some k)) =
     Some (mkRiscvMachine (map.put regs rd (Zmod.of_Z 4294967296 (Zmod.signed (Zmod.of_Z 4294967296 w)))) npc (Zmod.add npc 4) mem xa log (Some k')).
Proof.
  intros (Hx & z & Hl & Hd) Hrs Hrd Hg Hw.
  assert (Hrs0 : rs <> 0) by lia. assert (Hrd0 : rd <> 0) by lia.
  run1_prep Hd.
  regsimp. eexists. first [rewrite Hw | setoid_rewrite Hw | (cbn in Hw; rewrite Hw)]. regsimp. reflexivity.
Qed.

Lemma sm_lw4 regs z (m : mem32) x log k rt rs (v : bits 32) w :
  FetchAt m x (W z) (I_ (Lw rt rs 4)) -> 0 < rs < 32 -> 0 < rt < 32 ->
  map.get regs rs = Some v -> Memory.load_Z m (Zmod.add v (W 4)) 4 = Some w ->
  exists k', stepf (SM regs z m x log k) = Some (SM (map.put regs rt (W w)) (z + 4) m x log k').
Proof.
  intros F H1 H2 H3 H4. destruct (step_lw4_s regs (W z) (Zmod.add (W z) 4) m x log k rt rs v w F H1 H2 H3 H4) as [k' E].
  exists k'. unfold SM. rewrite W_p4. rewrite lw_val in E. exact E.
Qed.

Local Arguments W : simpl never.
Local Arguments map.put : simpl never. Local Arguments map.get : simpl never.
Local Arguments Boot0.TAB : simpl never. Local Arguments Boot0.PBUF : simpl never.

Lemma stageTa_regs (regs : regs32) : exists regs', sexec (slice 29 2) regs = Some regs' /\
    map.get regs' 5 = Some (W Boot0.TAB) /\ forall r, r <> 5 -> map.get regs' r = map.get regs r.
Proof.
  assert (Hs : slice 29 2 = [LUI t0 Boot0.TAB; ADDLO t0 Boot0.TAB]) by (vm_compute; reflexivity).
  rewrite Hs. unfold LUI, ADDLO.
  eexists; split.
  { cbn [sexec sx1]; cbn. gp. reflexivity. }
  refine (conj _ _).
  - gp. rewrite const_ok. reflexivity.
  - intros r H5. gp. reflexivity.
Qed.

Lemma stageTb_regs (regs : regs32) n : map.get regs 29 = Some (W n) -> map.get regs 5 = Some (W Boot0.TAB) ->
  exists regs', sexec (slice 32 3) regs = Some regs' /\
    map.get regs' 7 = Some (W (Boot0.TAB + 4 + 8 * n)) /\ forall r, r <> 7 -> map.get regs' r = map.get regs r.
Proof.
  intros G29 G5.
  assert (Hs : slice 32 3 = [I_ (Slli Boot0.t2 Boot0.t4 3); I_ (Addi Boot0.t2 Boot0.t2 4); I_ (Add Boot0.t2 Boot0.t2 t0)]) by (vm_compute; reflexivity).
  rewrite Hs.
  eexists; split.
  { assert (G29' : map.get regs Boot0.t4 = Some (W n)) by exact G29. assert (G5' : map.get regs Boot0.t0 = Some (W Boot0.TAB)) by exact G5.
    cbn [sexec sx1]; cbn. setoid_rewrite G29'. gp. setoid_rewrite G5'. gp. reflexivity. }
  refine (conj _ _).
  - gp. rewrite W_slu by lia. change (2 ^ 3) with 8. rewrite !W_add. replace (n * 8 + 4 + Boot0.TAB) with (Boot0.TAB + 4 + 8 * n) by lia. reflexivity.
  - intros r H7. gp. reflexivity.
Qed.

Lemma steps_one (s s' : RM) : stepf s = Some s' -> Boot0Safe.steps RM stepf 1 s = Some s'.
Proof. intros H. cbn [Boot0Safe.steps]. rewrite H. reflexivity. Qed.

Lemma TAB_val' : Boot0.TAB = 63076. Proof. vm_compute. reflexivity. Qed.

(** * Segment table : réglages 29-34 puis boucle 35-39 ([2n+1] mots) *)
Lemma segT (m0 : mem32) (x0 : @XAddrs 32) (HC : CodeF m0 x0) (m : mem32) (x : @XAddrs 32) (regs : regs32) log k (n d : Z) :
  0 <= n < 2 ^ 20 -> Memory.load_Z m0 (W Boot0.TAB) 4 = Some n ->
  Stable m0 m x0 x 16384 32768 -> Present m 16384 32768 ->
  (forall a, Boot0.TAB <= a < Boot0.TAB + 4 + 8 * n -> exists b, map.get m0 (W a) = Some b) ->
  map.get regs 6 = Some (W d) -> 16384 <= d -> d + 4 + 8 * n <= 32768 ->
  exists regs' m' x' k',
    Boot0Safe.steps RM stepf (2 + (1 + (3 + 5 * S (Z.to_nat (2 * n))))) (SM regs (Boot0.addr_of 29) m x log k) =
      Some (SM regs' (Boot0.addr_of 40) m' x' log k') /\
    map.get regs' 5 = Some (W (Boot0.TAB + 4 + 8 * n)) /\ map.get regs' 6 = Some (W (d + 4 + 8 * n)) /\
    map.get regs' 7 = Some (W (Boot0.TAB + 4 + 8 * n)) /\
    (forall r, r <> 5 -> r <> 6 -> r <> 7 -> r <> 28 -> r <> 29 -> map.get regs' r = map.get regs r) /\
    CopyProp m m' Boot0.TAB d (2 * n + 1) /\ Stable m0 m' x0 x' 16384 32768 /\ Present m' 16384 32768.
Proof.
  intros Hn Hld HS HP Hsrc G6 Hd1 Hd2.
  assert (P32 : 2 ^ 32 = 4294967296) by reflexivity. pose proof TAB_val' as TV.
  assert (HCm : CodeF m x) by exact (CodeF_stable m0 m x0 x HS HC).
  assert (Hn' : Z.of_nat (Z.to_nat (2 * n)) = 2 * n) by (apply Z2Nat.id; lia).
  assert (HT0 : 32768 <= Boot0.TAB) by lia.
  destruct (stage_go (fun r => map.get r 5 = Some (W Boot0.TAB) /\ forall q, q <> 5 -> map.get r q = map.get regs q) m x 29 2 regs log k HCm
     ltac:(vm_compute; reflexivity) (stageTa_regs regs)) as (regs1 & k1 & E1 & G5 & Fr1).
  change (Z.of_nat (29 + 2)) with 31 in E1. change (Z.of_nat 29) with 29 in E1.
  assert (Hld' : Memory.load_Z m (Zmod.add (W Boot0.TAB) (W 0)) 4 = Some n).
  { assert (HT : 32768 <= Boot0.TAB) by lia. rewrite W_add, Z.add_0_r. exact (eq_trans (load_stable m0 m x0 x 16384 32768 Boot0.TAB HS ltac:(lia) ltac:(lia) (or_intror HT)) Hld). }
  destruct (sm_lw regs1 (Boot0.addr_of 31) m x log k1 29 5 (W Boot0.TAB) n (CF m x HCm 31 _ ltac:(lia) ltac:(vm_compute; reflexivity))
     ltac:(lia) ltac:(lia) G5 Hld') as (k2 & E2).
  change (Z.of_nat 29) with 29 in E2.
  assert (G29 : map.get (map.put regs1 29 (W n)) 29 = Some (W n)) by (rewrite map.get_put_same; reflexivity).
  assert (G5b : map.get (map.put regs1 29 (W n)) 5 = Some (W Boot0.TAB)) by (rewrite map.get_put_diff by lia; exact G5).
  replace (Boot0.addr_of 31 + 4) with (Boot0.addr_of (Z.of_nat (32))) in E2 by (unfold Boot0.addr_of; lia).
  change (Z.of_nat 32) with 32 in E2.
  destruct (stage_go (fun r => map.get r 7 = Some (W (Boot0.TAB + 4 + 8 * n)) /\ forall q, q <> 7 -> map.get r q = map.get (map.put regs1 29 (W n)) q)
     m x 32 3 _ log k2 HCm ltac:(vm_compute; reflexivity) (stageTb_regs _ n G29 G5b)) as (regs3 & k3 & E3 & G7 & Fr3).
  change (Z.of_nat (32 + 3)) with 35 in E3. change (Z.of_nat 32) with 32 in E3.
  assert (G5c : map.get regs3 5 = Some (W Boot0.TAB)) by (rewrite Fr3 by lia; exact G5b).
  assert (G6c : map.get regs3 6 = Some (W d)).
  { rewrite Fr3 by lia. rewrite map.get_put_diff by lia. rewrite Fr1 by lia. exact G6. }
  destruct (copy_loop m0 x0 HC 35 5 6 28 5 7 log (Z.to_nat (2 * n)) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
      regs3 m x k3 Boot0.TAB d Boot0.TAB (Boot0.TAB + 4 + 8 * n) (or_introl (conj eq_refl eq_refl))
      ltac:(lia) ltac:(rewrite Hn'; lia) (or_intror HT0) ltac:(lia) ltac:(rewrite Hn'; lia)
      G5c G6c G7 ltac:(lia) ltac:(lia) ltac:(rewrite Hn'; lia) HS HP
      ltac:(intros a Ha; apply Hsrc; rewrite Hn' in Ha; lia))
    as (regs' & m' & x' & k' & E4 & R & C & S & P).
  destruct R as (w & A5 & A6 & Aw & Fr4).
  exists regs', m', x', k'.
  rewrite Hn' in A5, A6. 
  replace (Boot0.TAB + 4 * (2 * n + 1)) with (Boot0.TAB + 4 + 8 * n) in A5 by lia.
  replace (d + 4 * (2 * n + 1)) with (d + 4 + 8 * n) in A6 by lia.
  refine (conj _ (conj A5 (conj A6 (conj _ (conj _ (conj _ (conj S P))))))).
  - rewrite (Boot0Safe.steps_plus RM stepf 2), E1. rewrite (Boot0Safe.steps_plus RM stepf 1), (steps_one _ _ E2), (Boot0Safe.steps_plus RM stepf 3), E3.
    change (Z.of_nat (35)) with 35 in E4. exact E4.
  - rewrite Fr4 by lia. exact G7.
  - intros r H5 H6 H7 H28 H29. rewrite Fr4 by assumption. rewrite Fr3 by assumption.
    rewrite map.get_put_diff by lia. exact (Fr1 r H5).
  - rewrite Hn' in C. exact C.
Qed.
Print Assumptions segT.
