(** Jalon 6a (iii), boucles de copie de [boot0] : un tour de boucle (5 pas : [lw], [sw], [addi], [addi], [bne]), puis récurrence
    sur le nombre de tours. Les lemmes de pas gardent la trace sous la forme [Some k]. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties coqutil.Word.Properties.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require compiler.FlatToRiscvCommon.
From AizelinSBProofs Require Import Boot0Isa Boot0Steps Boot0Loop.
Open Scope Z_scope.

Local Instance mem32 : map.map (bits 32) Init.Byte.byte := SortedListWord.map 32 byte.
Local Instance mem32_ok : map.ok mem32 := SortedListWord.ok 32 byte.
Local Instance regs32 : map.map Z (bits 32) := SortedListZ.map (bits 32).
Local Instance regs32_ok : map.ok regs32 := SortedListZ.ok _.
Local Instance RV32I_bitwidth: FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.
Import riscv.Platform.RiscvMachine.

Local Arguments Memory.load_Z : simpl never.
Local Arguments Memory.store_bytes : simpl never.

(** * Lemmes de pas avec trace [Some] *)
Lemma step_lw_s regs pc npc (mem : mem32) xa log k rd rs (v : bits 32) w :
  FetchAt mem xa pc (I_ (Lw rd rs 0)) -> 0 < rs < 32 -> 0 < rd < 32 ->
  map.get regs rs = Some v -> Memory.load_Z mem (Zmod.add v (Zmod.of_Z 4294967296 0)) 4 = Some w ->
  exists k', stepf (mkRiscvMachine regs pc npc mem xa log (Some k)) =
     Some (mkRiscvMachine (map.put regs rd (Zmod.of_Z 4294967296 (Zmod.signed (Zmod.of_Z 4294967296 w)))) npc (Zmod.add npc 4) mem xa log (Some k')).
Proof.
  intros (Hx & z & Hl & Hd) Hrs Hrd Hg Hw.
  assert (Hrs0 : rs <> 0) by lia. assert (Hrd0 : rd <> 0) by lia.
  run1_prep Hd.
  regsimp. eexists. first [rewrite Hw | setoid_rewrite Hw | (cbn in Hw; rewrite Hw)]. regsimp. reflexivity.
Qed.

Lemma step_sw_s regs pc npc (mem mem' : mem32) xa log k rs1 rs2 (v x : bits 32) :
  FetchAt mem xa pc (I_ (Sw rs1 rs2 0)) -> 0 < rs1 < 32 -> 0 < rs2 < 32 ->
  map.get regs rs1 = Some v -> map.get regs rs2 = Some x ->
  Memory.store_bytes 4 mem (Zmod.add v (Zmod.of_Z 4294967296 0)) x = Some mem' ->
  exists k', stepf (mkRiscvMachine regs pc npc mem xa log (Some k)) =
     Some (mkRiscvMachine regs npc (Zmod.add npc 4) mem' (riscv.Spec.Primitives.invalidateWrittenXAddrs 4 (Zmod.add v (Zmod.of_Z 4294967296 0)) xa) log (Some k')).
Proof.
  intros (Hx & z & Hl & Hd) H1 H2 Hg1 Hg2 Hst.
  assert (H10 : rs1 <> 0) by lia. assert (H20 : rs2 <> 0) by lia.
  run1_prep Hd.
  regsimp. eexists. match goal with |- context [Memory.store_bytes 4 _ _ ?y] => replace y with x by (symmetry; exact (Zmod.of_Z_unsigned x)) end. first [rewrite Hst | setoid_rewrite Hst | (cbn in Hst; rewrite Hst)]. regsimp. reflexivity.
Qed.

Lemma step_addi_s regs pc npc (mem : mem32) xa log k rd rs imm (v : bits 32) :
  FetchAt mem xa pc (I_ (Addi rd rs imm)) -> 0 < rs < 32 -> 0 < rd < 32 -> map.get regs rs = Some v ->
  exists k', stepf (mkRiscvMachine regs pc npc mem xa log (Some k)) =
     Some (mkRiscvMachine (map.put regs rd (Zmod.add v (Zmod.of_Z 4294967296 imm))) npc (Zmod.add npc 4) mem xa log (Some k')).
Proof.
  intros (Hx & z & Hl & Hd) Hrs Hrd Hg.
  assert (Hrs0 : rs <> 0) by lia. assert (Hrd0 : rd <> 0) by lia.
  run1_prep Hd. regsimp. eexists. reflexivity.
Qed.

Lemma step_bne_eq_s regs pc npc (mem : mem32) xa log k r1 r2 imm (v1 v2 : bits 32) :
  FetchAt mem xa pc (I_ (Bne r1 r2 imm)) -> 0 < r1 < 32 -> 0 < r2 < 32 ->
  map.get regs r1 = Some v1 -> map.get regs r2 = Some v2 -> Zmod.eqb v1 v2 = true ->
  exists k', stepf (mkRiscvMachine regs pc npc mem xa log (Some k)) = Some (mkRiscvMachine regs npc (Zmod.add npc 4) mem xa log (Some k')).
Proof.
  intros (Hx & z & Hl & Hd) H1 H2 G1 G2 Heq.
  assert (H10 : r1 <> 0) by lia. assert (H20 : r2 <> 0) by lia.
  run1_prep Hd.
  regsimp.
  change (@Zmod.eqb 4294967296 v1 v2 = true) in Heq.
  rewrite Heq.
  eexists. reflexivity.
Qed.

Lemma step_bne_ne_s regs pc npc (mem : mem32) xa log k r1 r2 imm (v1 v2 : bits 32) :
  FetchAt mem xa pc (I_ (Bne r1 r2 imm)) -> 0 < r1 < 32 -> 0 < r2 < 32 ->
  map.get regs r1 = Some v1 -> map.get regs r2 = Some v2 -> Zmod.eqb v1 v2 = false ->
  Zmod.eqb (Zmod.umod (Zmod.add pc (Zmod.of_Z 4294967296 imm)) 4) (Zmod.of_Z 4294967296 0) = true ->
  exists k', stepf (mkRiscvMachine regs pc npc mem xa log (Some k)) =
     Some (mkRiscvMachine regs (Zmod.add pc (Zmod.of_Z 4294967296 imm)) (Zmod.add (Zmod.add pc (Zmod.of_Z 4294967296 imm)) 4) mem xa log (Some k')).
Proof.
  intros (Hx & z & Hl & Hd) H1 H2 G1 G2 Hne Hal.
  assert (H10 : r1 <> 0) by lia. assert (H20 : r2 <> 0) by lia.
  run1_prep Hd.
  regsimp.
  change (@Zmod.eqb 4294967296 v1 v2 = false) in Hne.
  rewrite Hne. cbn. rw_eqb Hal. cbn.
  eexists. reflexivity.
Qed.

(** * Briques : présence en mémoire, sources et écriture *)
Lemma W_p4 q : W (q + 4) = Zmod.add (W q) 4.
Proof. rewrite <- W_add. reflexivity. Qed.

Definition Present (m : mem32) (lo hi : Z) : Prop :=
  forall a, 0 <= a < 2 ^ 32 -> lo <= a < hi -> exists b, map.get m (W a) = Some b.

Lemma load_bytes_present (m : mem32) a n :
  (forall i, (i < n)%nat -> exists b, map.get m (Zmod.add a (bits.of_Z 32 (Z.of_nat i))) = Some b) ->
  exists bs, Map.Memory.load_bytes m a n = Some bs.
Proof.
  intros H. destruct (Map.Memory.load_bytes m a n) as [bs|] eqn:E; [eauto|]. exfalso.
  unfold Map.Memory.load_bytes in E. apply List.option_all_None in E as (i & Hi).
  rewrite List.nth_error_map in Hi.
  destruct (nth_error (Map.Memory.footprint a n) i) as [p|] eqn:Hp; [|discriminate].
  cbn in Hi. injection Hi as Hi.
  assert (Hlt : (i < n)%nat).
  { pose proof (List.nth_error_Some (Map.Memory.footprint a n) i) as HH. rewrite Hp, Map.Memory.length_footprint in HH.
    apply HH. discriminate. }
  rewrite (Map.Memory.nth_error_footprint_inbounds a n i Hlt) in Hp. injection Hp as <-.
  assert (Hi' : map.get m (Zmod.add a (bits.of_Z 32 (Z.of_nat i))) = None) by exact Hi.
  destruct (H i Hlt) as [b Hb]. rewrite Hb in Hi'. discriminate.
Qed.

Lemma present_load (m : mem32) p : 0 <= p -> p + 4 <= 2 ^ 32 ->
  (forall a, p <= a < p + 4 -> exists b, map.get m (W a) = Some b) ->
  exists w, Memory.load_Z m (W p) 4 = Some w.
Proof.
  intros Hp Hp4 H. unfold Memory.load_Z, Map.Memory.load_Z.
  destruct (load_bytes_present m (W p) 4) as [bs Hbs].
  { intros i Hi. replace (Zmod.add (W p) (bits.of_Z 32 (Z.of_nat i))) with (W (p + Z.of_nat i))
      by (unfold W; rewrite Zmod.of_Z_add; reflexivity).
    apply H. lia. }
  rewrite Hbs. eauto.
Qed.

Lemma load_present (m : mem32) p w : 0 <= p -> p + 4 <= 2 ^ 32 -> Memory.load_Z m (W p) 4 = Some w ->
  forall a, p <= a < p + 4 -> exists b, map.get m (W a) = Some b.
Proof.
  intros Hp Hp4 Hl a Ha. unfold Memory.load_Z, Map.Memory.load_Z in Hl.
  destruct (Map.Memory.load_bytes m (W p) 4) as [bs|] eqn:E; [|discriminate].
  pose proof (Memory.length_load_bytes m (W p) 4 bs E) as Hlen.
  pose proof (Memory.nth_error_load_bytes m (W p) 4 bs E (Z.to_nat (a - p)) ltac:(lia)) as Hn.
  rewrite Z2Nat.id in Hn by lia. rewrite W_add in Hn.
  assert (Hs : nth_error bs (Z.to_nat (a - p)) <> None).
  { intro Hc. apply nth_error_None in Hc. lia. }
  replace (p + (a - p)) with a in Hn by lia.
  destruct (nth_error bs (Z.to_nat (a - p))) as [b|]; [|contradiction].
  exists b. symmetry. exact Hn.
Qed.

Lemma store_ok (m : mem32) lo hi d x : Present m lo hi -> lo <= d -> d + 4 <= hi -> hi <= 2 ^ 32 -> 0 <= lo ->
  exists m', Memory.store_bytes 4 m (Zmod.add (W d) (W 0)) x = Some m'.
Proof.
  intros HP H1 H2 H3 H4. unfold Memory.store_bytes, Map.Memory.store_Z, Map.Memory.store_bytes.
  rewrite LittleEndianList.length_le_split.
  destruct (load_bytes_present m (Zmod.add (W d) (W 0)) 4) as [bs Hbs].
  { intros i Hi. replace (Zmod.add (Zmod.add (W d) (W 0)) (bits.of_Z 32 (Z.of_nat i))) with (W (d + Z.of_nat i))
      by (rewrite W_add; unfold W; rewrite Zmod.of_Z_add; f_equal; f_equal; lia).
    apply HP; lia. }
  rewrite Hbs. eauto.
Qed.

(** * États « séquentiels » : [pc = W z], [nextPc = pc + 4], trace [Some k] *)
Definition SM (regs : regs32) (z : Z) (m : mem32) (x : XAddrs) (log : _) (k : _) : RM :=
  mkRiscvMachine regs (W z) (Zmod.add (W z) 4) m x log (Some k).

Lemma sm_lw regs z (m : mem32) x log k rt rs (v : bits 32) w :
  FetchAt m x (W z) (I_ (Lw rt rs 0)) -> 0 < rs < 32 -> 0 < rt < 32 ->
  map.get regs rs = Some v -> Memory.load_Z m (Zmod.add v (W 0)) 4 = Some w ->
  exists k', stepf (SM regs z m x log k) = Some (SM (map.put regs rt (W w)) (z + 4) m x log k').
Proof.
  intros F H1 H2 H3 H4. destruct (step_lw_s regs (W z) (Zmod.add (W z) 4) m x log k rt rs v w F H1 H2 H3 H4) as [k' E].
  exists k'. unfold SM. rewrite W_p4. rewrite lw_val in E. exact E.
Qed.

Lemma sm_sw regs z (m m' : mem32) x log k rd rt (v xv : bits 32) :
  FetchAt m x (W z) (I_ (Sw rd rt 0)) -> 0 < rd < 32 -> 0 < rt < 32 ->
  map.get regs rd = Some v -> map.get regs rt = Some xv ->
  Memory.store_bytes 4 m (Zmod.add v (W 0)) xv = Some m' ->
  exists k', stepf (SM regs z m x log k) =
    Some (SM regs (z + 4) m' (riscv.Spec.Primitives.invalidateWrittenXAddrs 4 (Zmod.add v (W 0)) x) log k').
Proof.
  intros F H1 H2 H3 H4 H5. destruct (step_sw_s regs (W z) (Zmod.add (W z) 4) m m' x log k rd rt v xv F H1 H2 H3 H4 H5) as [k' E].
  exists k'. unfold SM. rewrite W_p4. exact E.
Qed.

Lemma sm_addi regs z (m : mem32) x log k rd rs imm (v : bits 32) :
  FetchAt m x (W z) (I_ (Addi rd rs imm)) -> 0 < rs < 32 -> 0 < rd < 32 -> map.get regs rs = Some v ->
  exists k', stepf (SM regs z m x log k) = Some (SM (map.put regs rd (Zmod.add v (W imm))) (z + 4) m x log k').
Proof.
  intros F H1 H2 H3. destruct (step_addi_s regs (W z) (Zmod.add (W z) 4) m x log k rd rs imm v F H1 H2 H3) as [k' E].
  exists k'. unfold SM. rewrite W_p4. exact E.
Qed.

Lemma sm_bne_eq regs z (m : mem32) x log k r1 r2 imm (v1 v2 : bits 32) :
  FetchAt m x (W z) (I_ (Bne r1 r2 imm)) -> 0 < r1 < 32 -> 0 < r2 < 32 ->
  map.get regs r1 = Some v1 -> map.get regs r2 = Some v2 -> Zmod.eqb v1 v2 = true ->
  exists k', stepf (SM regs z m x log k) = Some (SM regs (z + 4) m x log k').
Proof.
  intros F H1 H2 H3 H4 H5. destruct (step_bne_eq_s regs (W z) (Zmod.add (W z) 4) m x log k r1 r2 imm v1 v2 F H1 H2 H3 H4 H5) as [k' E].
  exists k'. unfold SM. rewrite W_p4. exact E.
Qed.

Lemma sm_bne_ne regs z (m : mem32) x log k r1 r2 imm (v1 v2 : bits 32) :
  FetchAt m x (W z) (I_ (Bne r1 r2 imm)) -> 0 < r1 < 32 -> 0 < r2 < 32 ->
  map.get regs r1 = Some v1 -> map.get regs r2 = Some v2 -> Zmod.eqb v1 v2 = false ->
  Zmod.eqb (Zmod.umod (W (z + imm)) 4) (W 0) = true ->
  exists k', stepf (SM regs z m x log k) = Some (SM regs (z + imm) m x log k').
Proof.
  intros F H1 H2 H3 H4 H5 Hal.
  assert (E1 : Zmod.add (W z) (Zmod.of_Z 4294967296 imm) = W (z + imm)) by (rewrite <- W_add; reflexivity).
  destruct (step_bne_ne_s regs (W z) (Zmod.add (W z) 4) m x log k r1 r2 imm v1 v2 F H1 H2 H3 H4 H5) as [k' E].
  { rewrite E1. exact Hal. }
  exists k'. unfold SM. rewrite E1 in E. exact E.
Qed.

(** Effet d'un tour sur les registres : [rs], [rd] avancés, [rt] reçoit un mot, les autres inchangés. *)
Definition RU (regs regs' : regs32) (rs rd rt : Z) (vs vd : bits 32) : Prop :=
  exists w, map.get regs' rs = Some vs /\ map.get regs' rd = Some vd /\ map.get regs' rt = Some w /\
    forall r, r <> rs -> r <> rd -> r <> rt -> map.get regs' r = map.get regs r.

Lemma RU_trans regs regs1 regs2 rs rd rt vs vd vs' vd' :
  RU regs regs1 rs rd rt vs vd -> RU regs1 regs2 rs rd rt vs' vd' -> RU regs regs2 rs rd rt vs' vd'.
Proof.
  intros (w1 & A1 & B1 & C1 & D1) (w2 & A2 & B2 & C2 & D2). exists w2. repeat split; try assumption.
  intros r H1 H2 H3. rewrite (D2 r H1 H2 H3). apply D1; assumption.
Qed.

Lemma trip_core (m0 m : mem32) (x0 x : XAddrs) lo hi q s d rs rd rt (regs : regs32) log k :
  0 <= q -> q + 20 <= 2 ^ 32 -> (q + 20 <= lo \/ hi <= q) ->
  0 <= s -> s + 4 <= 2 ^ 32 -> (s + 4 <= lo \/ hi <= s) ->
  0 <= lo -> lo <= d -> d + 4 <= hi -> hi <= 2 ^ 32 ->
  0 < rs < 32 -> 0 < rd < 32 -> 0 < rt < 32 -> rs <> rd -> rt <> rs -> rt <> rd ->
  map.get regs rs = Some (W s) -> map.get regs rd = Some (W d) ->
  FetchAt m0 x0 (W q) (I_ (Lw rt rs 0)) -> FetchAt m0 x0 (W (q + 4)) (I_ (Sw rd rt 0)) ->
  FetchAt m0 x0 (W (q + 8)) (I_ (Addi rs rs 4)) -> FetchAt m0 x0 (W (q + 12)) (I_ (Addi rd rd 4)) ->
  Stable m0 m x0 x lo hi -> Present m lo hi -> (exists w, Memory.load_Z m0 (W s) 4 = Some w) ->
  exists regs' m' x' k',
    Boot0Safe.steps RM stepf 4 (SM regs q m x log k) = Some (SM regs' (q + 16) m' x' log k') /\
    RU regs regs' rs rd rt (W (s + 4)) (W (d + 4)) /\
    (forall a, 0 <= a < 2 ^ 32 -> map.get m' (W a) =
       if ((d <=? a) && (a <? d + 4))%bool then map.get m (W (a - d + s)) else map.get m (W a)) /\
    Stable m0 m' x0 x' lo hi /\ Present m' lo hi.
Proof.
  intros Hq Hq20 Hqz Hs Hs4 Hsz Hlo Hd1 Hd2 Hhi Hrs Hrd Hrt Hsd Hts Htd Gs Gd F0 F1 F2 F3 HS HP (w & Hw0).
  assert (Hw : Memory.load_Z m (W s) 4 = Some w).
  { exact (eq_trans (load_stable m0 m x0 x lo hi s HS Hs Hs4 Hsz) Hw0). }
  assert (G0 : FetchAt m x (W q) (I_ (Lw rt rs 0))) by (apply (FetchAt_stable m0 m x0 x lo hi q _ HS Hq ltac:(lia) ltac:(lia) F0)).
  assert (G1 : FetchAt m x (W (q + 4)) (I_ (Sw rd rt 0))) by (apply (FetchAt_stable m0 m x0 x lo hi (q + 4) _ HS ltac:(lia) ltac:(lia) ltac:(lia) F1)).
  assert (G2 : FetchAt m x (W (q + 8)) (I_ (Addi rs rs 4))) by (apply (FetchAt_stable m0 m x0 x lo hi (q + 8) _ HS ltac:(lia) ltac:(lia) ltac:(lia) F2)).
  assert (G3 : FetchAt m x (W (q + 12)) (I_ (Addi rd rd 4))) by (apply (FetchAt_stable m0 m x0 x lo hi (q + 12) _ HS ltac:(lia) ltac:(lia) ltac:(lia) F3)).
  assert (Hadd0 : forall a, Zmod.add (W a) (W 0) = W a) by (intros a; rewrite W_add, Z.add_0_r; reflexivity).
  destruct (sm_lw regs q m x log k rt rs (W s) w G0 ltac:(lia) ltac:(lia) Gs ltac:(rewrite Hadd0; exact Hw)) as [k1 E1].
  set (regs1 := map.put regs rt (W w)) in *.
  assert (G1d : map.get regs1 rd = Some (W d)) by (subst regs1; rewrite map.get_put_diff by congruence; exact Gd).
  assert (G1t : map.get regs1 rt = Some (W w)) by (subst regs1; apply map.get_put_same).
  assert (G1s : map.get regs1 rs = Some (W s)) by (subst regs1; rewrite map.get_put_diff by congruence; exact Gs).
  destruct (store_ok m lo hi d (W w) HP Hd1 Hd2 Hhi Hlo) as [m' Hst].
  destruct (sm_sw regs1 (q + 4) m m' x log k1 rd rt (W d) (W w) G1 ltac:(lia) ltac:(lia) G1d G1t Hst) as [k2 E2].
  set (x' := riscv.Spec.Primitives.invalidateWrittenXAddrs 4 (Zmod.add (W d) (W 0)) x) in *.
  assert (Hcopy : forall a, 0 <= a < 2 ^ 32 -> map.get m' (W a) =
       if ((d <=? a) && (a <? d + 4))%bool then map.get m (W (a - d + s)) else map.get m (W a)).
  { exact (word_copy m m' s d w Hs Hs4 ltac:(lia) ltac:(lia) Hw Hst). }
  assert (HS' : Stable m0 m' x0 x' lo hi).
  { apply (Stable_store m0 m m' x0 x lo hi d HS Hd1 Hd2 Hhi Hlo).
    intros a Ha Hn. rewrite Hcopy by assumption.
    destruct ((d <=? a) && (a <? d + 4))%bool eqn:Hc; [|reflexivity].
    apply Bool.andb_true_iff in Hc as [C1 C2]. apply Z.leb_le in C1. apply Z.ltb_lt in C2. lia. }
  assert (G2' : FetchAt m' x' (W (q + 8)) (I_ (Addi rs rs 4))).
  { apply (FetchAt_stable m0 m' x0 x' lo hi (q + 8) _ HS' ltac:(lia) ltac:(lia) ltac:(lia) F2). }
  assert (G3' : FetchAt m' x' (W (q + 12)) (I_ (Addi rd rd 4))).
  { apply (FetchAt_stable m0 m' x0 x' lo hi (q + 12) _ HS' ltac:(lia) ltac:(lia) ltac:(lia) F3). }
  destruct (sm_addi regs1 (q + 8) m' x' log k2 rs rs 4 (W s) G2' ltac:(lia) ltac:(lia) G1s) as [k3 E3].
  destruct (sm_addi (map.put regs1 rs (Zmod.add (W s) (W 4))) (q + 12) m' x' log k3 rd rd 4 (W d) G3' ltac:(lia) ltac:(lia)
              ltac:(rewrite map.get_put_diff by congruence; exact G1d)) as [k4 E4].
  exists (map.put (map.put regs1 rs (Zmod.add (W s) (W 4))) rd (Zmod.add (W d) (W 4))), m', x', k4.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - cbn [Boot0Safe.steps]. rewrite E1, E2.
    replace (q + 4 + 4) with (q + 8) by lia. rewrite E3.
    replace (q + 8 + 4) with (q + 12) by lia. rewrite E4.
    replace (q + 12 + 4) with (q + 16) by lia. reflexivity.
  - exists (W w). rewrite !W_add in *. repeat split.
    + rewrite map.get_put_diff by congruence. rewrite map.get_put_same. rewrite <- W_add. reflexivity.
    + rewrite map.get_put_same. rewrite <- W_add. reflexivity.
    + rewrite map.get_put_diff by congruence. rewrite map.get_put_diff by congruence. exact G1t.
    + intros r H1 H2 H3. rewrite map.get_put_diff by congruence. rewrite map.get_put_diff by congruence.
      subst regs1. rewrite map.get_put_diff by congruence. reflexivity.
  - exact Hcopy.
  - exact HS'.
  - intros a Ha Hl. rewrite Hcopy by assumption.
    destruct ((d <=? a) && (a <? d + 4))%bool eqn:Hc.
    + apply Bool.andb_true_iff in Hc as [C1 C2]. apply Z.leb_le in C1. apply Z.ltb_lt in C2.
      assert (Hb : exists b, map.get m (W (a - d + s)) = Some b).
      { destruct (load_present m s w Hs Hs4 Hw (a - d + s) ltac:(lia)) as [b Hb]. exists b. exact Hb. }
      exact Hb.
    + apply HP; assumption.
Qed.

(** Valeurs lues par le [bne] après un tour. *)
Lemma trip_bne_vals (regs regs' : regs32) rs rd rt rc re s d c e :
  RU regs regs' rs rd rt (W (s + 4)) (W (d + 4)) -> (rc = rs /\ c = s) \/ (rc = rd /\ c = d) ->
  re <> rs -> re <> rd -> re <> rt -> map.get regs re = Some (W e) ->
  map.get regs' rc = Some (W (c + 4)) /\ map.get regs' re = Some (W e).
Proof.
  intros (w & A & B & C & D) Hc H1 H2 H3 Hre. split.
  - destruct Hc as [ [-> ->]|[-> ->] ]; assumption.
  - rewrite D by assumption. exact Hre.
Qed.

Section Trip.
  Context (m0 m : mem32) (x0 x : @XAddrs 32) (lo hi q s d : Z) (rs rd rt rc re : Z) (c e : Z) (regs : regs32) (log : list LogItem) (k : list LeakageEvent).
  Hypothesis Hq : 0 <= q. Hypothesis Hq20 : q + 20 <= 2 ^ 32. Hypothesis Hqz : q + 20 <= lo \/ hi <= q.
  Hypothesis Hs : 0 <= s. Hypothesis Hs4 : s + 4 <= 2 ^ 32. Hypothesis Hsz : s + 4 <= lo \/ hi <= s.
  Hypothesis Hlo : 0 <= lo. Hypothesis Hd1 : lo <= d. Hypothesis Hd2 : d + 4 <= hi. Hypothesis Hhi : hi <= 2 ^ 32.
  Hypothesis Hrs : 0 < rs < 32. Hypothesis Hrd : 0 < rd < 32. Hypothesis Hrt : 0 < rt < 32. Hypothesis Hre : 0 < re < 32.
  Hypothesis Hrc : (rc = rs /\ c = s) \/ (rc = rd /\ c = d).
  Hypothesis Hsd : rs <> rd. Hypothesis Hts : rt <> rs. Hypothesis Htd : rt <> rd.
  Hypothesis Hes : re <> rs. Hypothesis Hed : re <> rd. Hypothesis Het : re <> rt.
  Hypothesis Gs : map.get regs rs = Some (W s). Hypothesis Gd : map.get regs rd = Some (W d). Hypothesis Ge : map.get regs re = Some (W e).
  Hypothesis He : 0 <= e < 2 ^ 32. Hypothesis Hc4 : c + 4 < 2 ^ 32. Hypothesis Hc0 : 0 <= c.
  Hypothesis F0 : FetchAt m0 x0 (W q) (I_ (Lw rt rs 0)).
  Hypothesis F1 : FetchAt m0 x0 (W (q + 4)) (I_ (Sw rd rt 0)).
  Hypothesis F2 : FetchAt m0 x0 (W (q + 8)) (I_ (Addi rs rs 4)).
  Hypothesis F3 : FetchAt m0 x0 (W (q + 12)) (I_ (Addi rd rd 4)).
  Hypothesis F4 : FetchAt m0 x0 (W (q + 16)) (I_ (Bne rc re (-16))).
  Hypothesis Hal : Zmod.eqb (Zmod.umod (W q) 4) (W 0) = true.
  Hypothesis HS : Stable m0 m x0 x lo hi. Hypothesis HP : Present m lo hi.
  Hypothesis Hsrc : exists w, Memory.load_Z m0 (W s) 4 = Some w.

  Lemma trip_with_bne : exists regs' m' x' k',
    Boot0Safe.steps RM stepf 4 (SM regs q m x log k) = Some (SM regs' (q + 16) m' x' log k') /\
    RU regs regs' rs rd rt (W (s + 4)) (W (d + 4)) /\
    (forall a, 0 <= a < 2 ^ 32 -> map.get m' (W a) =
       if ((d <=? a) && (a <? d + 4))%bool then map.get m (W (a - d + s)) else map.get m (W a)) /\
    Stable m0 m' x0 x' lo hi /\ Present m' lo hi /\
    map.get regs' rc = Some (W (c + 4)) /\ map.get regs' re = Some (W e) /\ FetchAt m' x' (W (q + 16)) (I_ (Bne rc re (-16))).
  Proof.
    destruct (trip_core m0 m x0 x lo hi q s d rs rd rt regs log k Hq Hq20 Hqz Hs Hs4 Hsz Hlo Hd1 Hd2 Hhi Hrs Hrd Hrt Hsd Hts Htd
      Gs Gd F0 F1 F2 F3 HS HP Hsrc) as (regs' & m' & x' & k' & E & R & C & S & P).
    destruct (trip_bne_vals regs regs' rs rd rt rc re s d c e R Hrc Hes Hed Het Ge) as [V1 V2].
    exists regs', m', x', k'. refine (conj E (conj R (conj C (conj S (conj P (conj V1 (conj V2 _))))))).
    apply (FetchAt_stable m0 m' x0 x' lo hi (q + 16) _ S ltac:(lia) ltac:(lia) ltac:(lia) F4).
  Qed.

  Lemma trip_jump : (c + 4 <> e) ->
    exists regs' m' x' k',
      Boot0Safe.steps RM stepf 5 (SM regs q m x log k) = Some (SM regs' q m' x' log k') /\
      RU regs regs' rs rd rt (W (s + 4)) (W (d + 4)) /\
      (forall a, 0 <= a < 2 ^ 32 -> map.get m' (W a) =
         if ((d <=? a) && (a <? d + 4))%bool then map.get m (W (a - d + s)) else map.get m (W a)) /\
      Stable m0 m' x0 x' lo hi /\ Present m' lo hi.
  Proof.
    intros Hne. destruct trip_with_bne as (regs' & m' & x' & k' & E & R & C & S & P & V1 & V2 & F).
    assert (Hn : Zmod.eqb (W (c + 4)) (W e) = false) by (rewrite W_eqb by lia; apply Z.eqb_neq; lia).
    destruct (sm_bne_ne regs' (q + 16) m' x' log k' rc re (-16) (W (c + 4)) (W e) F ltac:(lia) ltac:(lia) V1 V2 Hn
              ltac:(replace (q + 16 + -16) with q by lia; exact Hal)) as [k5 E5].
    replace (q + 16 + -16) with q in E5 by lia.
    exists regs', m', x', k5. refine (conj _ (conj R (conj C (conj S P)))).
    replace 5%nat with (4 + 1)%nat by reflexivity. rewrite (Boot0Safe.steps_plus RM stepf 4 1), E. cbn [Boot0Safe.steps]. rewrite E5. reflexivity.
  Qed.

  Lemma trip_exit : (c + 4 = e) ->
    exists regs' m' x' k',
      Boot0Safe.steps RM stepf 5 (SM regs q m x log k) = Some (SM regs' (q + 20) m' x' log k') /\
      RU regs regs' rs rd rt (W (s + 4)) (W (d + 4)) /\
      (forall a, 0 <= a < 2 ^ 32 -> map.get m' (W a) =
         if ((d <=? a) && (a <? d + 4))%bool then map.get m (W (a - d + s)) else map.get m (W a)) /\
      Stable m0 m' x0 x' lo hi /\ Present m' lo hi.
  Proof.
    intros Heq. destruct trip_with_bne as (regs' & m' & x' & k' & E & R & C & S & P & V1 & V2 & F).
    assert (Hn : Zmod.eqb (W (c + 4)) (W e) = true) by (rewrite W_eqb by lia; apply Z.eqb_eq; lia).
    destruct (sm_bne_eq regs' (q + 16) m' x' log k' rc re (-16) (W (c + 4)) (W e) F ltac:(lia) ltac:(lia) V1 V2 Hn) as [k5 E5].
    exists regs', m', x', k5. refine (conj _ (conj R (conj C (conj S P)))).
    replace 5%nat with (4 + 1)%nat by reflexivity. rewrite (Boot0Safe.steps_plus RM stepf 4 1), E. cbn [Boot0Safe.steps].
    replace (q + 20) with (q + 16 + 4) by lia. rewrite E5. reflexivity.
  Qed.
End Trip.

(** * Récurrence sur le nombre de tours *)
(** [m'] est [m] où les [n] mots à partir de [s] ont été recopiés à partir de [d] (n entier relatif, 4 octets par mot). *)
Definition CopyProp (m m' : mem32) (s d n : Z) : Prop :=
  forall a, 0 <= a < 2 ^ 32 -> map.get m' (W a) =
    if ((d <=? a) && (a <? d + 4 * n))%bool then map.get m (W (a - d + s)) else map.get m (W a).

Lemma rng d a e : ((d <=? a) && (a <? e))%bool = true <-> (d <= a < e).
Proof. rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. tauto. Qed.
Lemma rng_f d a e : ((d <=? a) && (a <? e))%bool = false <-> ~ (d <= a < e).
Proof. rewrite <- Bool.not_true_iff_false, rng. tauto. Qed.

Lemma CopyProp_1 m m' s d :
  (forall a, 0 <= a < 2 ^ 32 -> map.get m' (W a) =
     if ((d <=? a) && (a <? d + 4))%bool then map.get m (W (a - d + s)) else map.get m (W a)) -> CopyProp m m' s d 1.
Proof. intros H a Ha. rewrite (H a Ha). replace (d + 4 * 1) with (d + 4) by lia. reflexivity. Qed.

Lemma CopyProp_comp m m1 m' lo hi s d n :
  0 <= s -> 0 <= n -> s + 4 * (n + 1) <= 2 ^ 32 -> (s + 4 * (n + 1) <= lo \/ hi <= s) -> lo <= d -> d + 4 * (n + 1) <= hi ->
  CopyProp m m1 s d 1 -> CopyProp m1 m' (s + 4) (d + 4) n -> CopyProp m m' s d (n + 1).
Proof.
  intros Hs Hn Hs2 Hsz Hd Hd2 H1 H2 a Ha.
  rewrite (H2 a Ha).
  destruct (((d + 4) <=? a) && (a <? d + 4 + 4 * n))%bool eqn:C1.
  - apply rng in C1.
    replace (a - (d + 4) + (s + 4)) with (a - d + s) by lia.
    rewrite (H1 (a - d + s) ltac:(lia)).
    destruct (((d <=? a - d + s) && (a - d + s <? d + 4 * 1))%bool) eqn:C2.
    + apply rng in C2. lia.
    + destruct (((d <=? a) && (a <? d + 4 * (n + 1)))%bool) eqn:C3; [reflexivity|].
      apply rng_f in C3. lia.
  - apply rng_f in C1. rewrite (H1 a Ha).
    destruct (((d <=? a) && (a <? d + 4 * 1))%bool) eqn:C2.
    + apply rng in C2. destruct (((d <=? a) && (a <? d + 4 * (n + 1)))%bool) eqn:C3; [reflexivity|]. apply rng_f in C3. lia.
    + apply rng_f in C2. destruct (((d <=? a) && (a <? d + 4 * (n + 1)))%bool) eqn:C3; [|reflexivity].
      apply rng in C3. lia.
Qed.

Section Loop.
  Context (m0 : mem32) (x0 : @XAddrs 32) (lo hi q : Z) (rs rd rt rc re : Z) (log : list LogItem).
  Hypothesis Hq : 0 <= q. Hypothesis Hq20 : q + 20 <= 2 ^ 32. Hypothesis Hqz : q + 20 <= lo \/ hi <= q.
  Hypothesis Hlo : 0 <= lo. Hypothesis Hhi : hi <= 2 ^ 32.
  Hypothesis Hrs : 0 < rs < 32. Hypothesis Hrd : 0 < rd < 32. Hypothesis Hrt : 0 < rt < 32. Hypothesis Hre : 0 < re < 32.
  Hypothesis Hsd : rs <> rd. Hypothesis Hts : rt <> rs. Hypothesis Htd : rt <> rd.
  Hypothesis Hes : re <> rs. Hypothesis Hed : re <> rd. Hypothesis Het : re <> rt.
  Hypothesis F0 : FetchAt m0 x0 (W q) (I_ (Lw rt rs 0)).
  Hypothesis F1 : FetchAt m0 x0 (W (q + 4)) (I_ (Sw rd rt 0)).
  Hypothesis F2 : FetchAt m0 x0 (W (q + 8)) (I_ (Addi rs rs 4)).
  Hypothesis F3 : FetchAt m0 x0 (W (q + 12)) (I_ (Addi rd rd 4)).
  Hypothesis F4 : FetchAt m0 x0 (W (q + 16)) (I_ (Bne rc re (-16))).
  Hypothesis Hal : Zmod.eqb (Zmod.umod (W q) 4) (W 0) = true.

  (** [n + 1] tours (do-while) : du début de la boucle à la sortie ([pc = q + 20]). *)
  Lemma loop_run (n : nat) : forall (regs : regs32) (m : mem32) (x : @XAddrs 32) (k : list LeakageEvent) s d c e,
    (rc = rs /\ c = s) \/ (rc = rd /\ c = d) ->
    0 <= s -> s + 4 * (Z.of_nat n + 1) <= 2 ^ 32 -> (s + 4 * (Z.of_nat n + 1) <= lo \/ hi <= s) ->
    lo <= d -> d + 4 * (Z.of_nat n + 1) <= hi ->
    map.get regs rs = Some (W s) -> map.get regs rd = Some (W d) -> map.get regs re = Some (W e) ->
    0 <= e < 2 ^ 32 -> 0 <= c -> c + 4 * (Z.of_nat n + 1) = e ->
    Stable m0 m x0 x lo hi -> Present m lo hi ->
    (forall a, s <= a < s + 4 * (Z.of_nat n + 1) -> exists b, map.get m0 (W a) = Some b) ->
    exists regs' m' x' k',
      Boot0Safe.steps RM stepf (5 * S n) (SM regs q m x log k) = Some (SM regs' (q + 20) m' x' log k') /\
      RU regs regs' rs rd rt (W (s + 4 * (Z.of_nat n + 1))) (W (d + 4 * (Z.of_nat n + 1))) /\
      CopyProp m m' s d (Z.of_nat n + 1) /\ Stable m0 m' x0 x' lo hi /\ Present m' lo hi.
  Proof.
    induction n as [|n IH]; intros regs m x k s d c e Hrc Hs Hs2 Hsz Hd1 Hd2 Gs Gd Ge He Hc0 Hce HS HP Hsrc.
    - assert (Hsrc' : exists w, Memory.load_Z m0 (W s) 4 = Some w).
      { apply present_load; [lia|lia|]. intros a Ha. apply Hsrc. cbn in *. lia. }
      destruct (trip_exit m0 m x0 x lo hi q s d rs rd rt rc re c e regs log k Hq Hq20 Hqz ltac:(lia) ltac:(cbn in *; lia)
                  ltac:(cbn in *; lia) Hlo Hd1 ltac:(cbn in *; lia) Hhi Hrs Hrd Hrt Hre Hrc Hsd Hts Htd Hes Hed Het Gs Gd Ge He
                  ltac:(cbn in *; lia) Hc0 F0 F1 F2 F3 F4 HS HP Hsrc' ltac:(cbn in *; lia)) as (regs' & m' & x' & k' & E & R & C & S & P).
      exists regs', m', x', k'. cbn [Z.of_nat Pos.of_succ_nat Pos.to_nat] in *.
      refine (conj _ (conj _ (conj _ (conj S P)))).
      + exact E.
      + replace (s + 4 * (0 + 1)) with (s + 4) by lia. replace (d + 4 * (0 + 1)) with (d + 4) by lia. exact R.
      + replace (0 + 1) with 1 by lia. apply CopyProp_1. exact C.
    - assert (Hsrc' : exists w, Memory.load_Z m0 (W s) 4 = Some w).
      { apply present_load; [lia|lia|]. intros a Ha. apply Hsrc. rewrite Nat2Z.inj_succ in *. lia. }
      rewrite Nat2Z.inj_succ in *. rewrite <- Z.add_1_r in *.
      destruct (trip_jump m0 m x0 x lo hi q s d rs rd rt rc re c e regs log k Hq Hq20 Hqz ltac:(lia) ltac:(lia)
                  ltac:(lia) Hlo Hd1 ltac:(lia) Hhi Hrs Hrd Hrt Hre Hrc Hsd Hts Htd Hes Hed Het Gs Gd Ge He
                  ltac:(lia) Hc0 F0 F1 F2 F3 F4 Hal HS HP Hsrc' ltac:(lia)) as (regs1 & m1 & x1 & k1 & E1 & R1 & C1 & S1 & P1).
      destruct R1 as (w1 & A1 & B1 & Cc1 & D1).
      assert (R1' : RU regs regs1 rs rd rt (W (s + 4)) (W (d + 4))) by (exists w1; repeat split; assumption).
      destruct (IH regs1 m1 x1 k1 (s + 4) (d + 4) (c + 4) e ltac:(destruct Hrc as [ [-> ->]|[-> ->] ]; [left|right]; split; reflexivity)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) A1 B1 ltac:(rewrite D1 by assumption; exact Ge)
                  He ltac:(lia) ltac:(lia) S1 P1 ltac:(intros a Ha; apply Hsrc; lia))
        as (regs' & m' & x' & k' & E2 & R2 & C2 & S2 & P2).
      exists regs', m', x', k'.
      refine (conj _ (conj _ (conj _ (conj S2 P2)))).
      + replace (5 * S (S n))%nat with (5 + 5 * S n)%nat by lia. rewrite (Boot0Safe.steps_plus RM stepf 5 (5 * S n)), E1. exact E2.
      + replace (s + 4 * (Z.of_nat n + 1 + 1)) with (s + 4 + 4 * (Z.of_nat n + 1)) by lia.
        replace (d + 4 * (Z.of_nat n + 1 + 1)) with (d + 4 + 4 * (Z.of_nat n + 1)) by lia.
        exact (RU_trans regs regs1 regs' rs rd rt _ _ _ _ R1' R2).
      + apply (CopyProp_comp m m1 m' lo hi s d (Z.of_nat n + 1)); try lia.
        * apply CopyProp_1. exact C1.
        * exact C2.
  Qed.
End Loop.

Print Assumptions trip_jump.
Print Assumptions trip_exit.
Print Assumptions loop_run.
