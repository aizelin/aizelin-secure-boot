(** Jalon 6a (iii), copie par mots : propriété extensionnelle d'un [lw]/[sw] et boucle de copie générique de [boot0]. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties coqutil.Word.Properties.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.LeakageOfInstr.
Require compiler.FlatToRiscvCommon.
From AizelinSBProofs Require Import Boot0Isa Boot0Steps.
Open Scope Z_scope.

Local Instance mem32 : map.map (bits 32) Init.Byte.byte := SortedListWord.map 32 byte.
Local Instance mem32_ok : map.ok mem32 := SortedListWord.ok 32 byte.
Local Instance regs32 : map.map Z (bits 32) := SortedListZ.map (bits 32).
Local Instance regs32_ok : map.ok regs32 := SortedListZ.ok _.
Local Instance RV32I_bitwidth: FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.
Import riscv.Platform.RiscvMachine.

Definition W (a : Z) : bits 32 := Zmod.of_Z (2 ^ 32) a.
Lemma W_lit a : Zmod.of_Z 4294967296 a = W a. Proof. reflexivity. Qed.
Lemma W_unsigned a : 0 <= a < 2 ^ 32 -> Zmod.unsigned (W a) = a.
Proof. intros. apply bits.unsigned_of_Z_small. lia. Qed.
Lemma W_add a b : Zmod.add (W a) (W b) = W (a + b).
Proof. unfold W. rewrite Zmod.of_Z_add. reflexivity. Qed.
Lemma W_inj a b : 0 <= a < 2 ^ 32 -> 0 <= b < 2 ^ 32 -> W a = W b -> a = b.
Proof. intros Ha Hb H. apply (f_equal Zmod.unsigned) in H. rewrite !W_unsigned in H by assumption. exact H. Qed.
Lemma W_eqb a b : 0 <= a < 2 ^ 32 -> 0 <= b < 2 ^ 32 -> Zmod.eqb (W a) (W b) = Z.eqb a b.
Proof.
  intros Ha Hb. destruct (Z.eqb a b) eqn:E.
  - apply Z.eqb_eq in E. subst. apply Zmod.eqb_eq. reflexivity.
  - apply Z.eqb_neq in E. destruct (Zmod.eqb (W a) (W b)) eqn:E2; [|reflexivity].
    apply Zmod.eqb_eq in E2. exfalso. apply E. apply W_inj; assumption.
Qed.

Lemma W_zero : W 0 = Zmod.zero.
Proof. unfold W. apply Zmod.unsigned_inj. rewrite Zmod.unsigned_of_Z. cbn. reflexivity. Qed.
Lemma W_sub_add0 a d : Zmod.sub (W a) (Zmod.add (W d) (W 0)) = W (a - d).
Proof. rewrite W_zero. unfold W. rewrite Zmod.of_Z_sub. ring. Qed.
Lemma W_unsigned_mod a : Zmod.unsigned (W a) = a mod 2 ^ 32.
Proof. unfold W. apply Zmod.unsigned_of_Z. Qed.

Local Arguments Map.Memory.load_bytes : simpl never.

(** Un mot recopié : [lw] à [s] puis [sw] à [d] ; la mémoire résultante est décrite octet par octet. *)
Lemma word_copy (m m' : mem32) s d w :
  0 <= s -> s + 4 <= 2 ^ 32 -> 0 <= d -> d + 4 <= 2 ^ 32 ->
  Memory.load_Z m (W s) 4 = Some w ->
  Memory.store_bytes 4 m (Zmod.add (W d) (W 0)) (W w) = Some m' ->
  forall a, 0 <= a < 2 ^ 32 ->
    map.get m' (W a) = if ((d <=? a) && (a <? d + 4))%bool then map.get m (W (a - d + s)) else map.get m (W a).
Proof.
  intros Hs Hs4 Hd Hd4 Hld Hst a Ha.
  unfold Memory.load_Z in Hld.
  destruct (Map.Memory.load_bytes m (W s) 4) as [bs|] eqn:Hb; [|discriminate].
  injection Hld as <-.
  pose proof (Memory.length_load_bytes m (W s) 4 bs Hb) as Hlen.
  unfold Memory.store_bytes, Map.Memory.store_Z, Map.Memory.store_bytes in Hst.
  assert (Hu : Zmod.unsigned (W (LittleEndianList.le_combine bs)) = LittleEndianList.le_combine bs).
  { apply (unsigned_of_Z_le_combine 4 bs Hlen). }
  assert (E : LittleEndianList.le_split 4 (Zmod.unsigned (W (LittleEndianList.le_combine bs))) = bs).
  { rewrite Hu. pose proof (LittleEndianList.split_le_combine bs) as H. rewrite Hlen in H. exact H. }
  assert (Hst' : match Map.Memory.load_bytes m (W d + W 0) (length bs) with
                 | Some _ => Some (Memory.unchecked_store_bytes m (W d + W 0) bs) | None => None end = Some m')
    by (rewrite <- E; exact Hst).
  rewrite Hlen in Hst'.
  assert (Hm' : m' = Memory.unchecked_store_bytes m (W d + W 0) bs).
  { destruct (Map.Memory.load_bytes m (W d + W 0) 4); [injection Hst' as <-; reflexivity | discriminate]. }
  subst m'. clear Hst Hst' E Hu.
  unfold Memory.unchecked_store_bytes.
  rewrite map.get_putmany_dec, (map.get_of_list_word_at (width:=32) ltac:(lia)).
  rewrite W_sub_add0, W_unsigned_mod.
  destruct (((d <=? a) && (a <? d + 4))%bool) eqn:Hc.
  - apply Bool.andb_true_iff in Hc as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
    rewrite Z.mod_small by lia.
    pose proof (Memory.nth_error_load_bytes m (W s) 4 bs Hb (Z.to_nat (a - d)) ltac:(lia)) as Hn.
    rewrite Z2Nat.id in Hn by lia.
    rewrite W_add in Hn.
    replace (a - d + s) with (s + (a - d)) by lia.
    destruct (nth_error bs (Z.to_nat (a - d))) as [v|] eqn:En.
    + exact Hn.
    + apply nth_error_None in En. lia.
  - assert (Hn : nth_error bs (Z.to_nat ((a - d) mod 2 ^ 32)) = None).
    { apply nth_error_None. rewrite Hlen.
      apply Bool.andb_false_iff in Hc.
      assert (Hr : 0 <= (a - d) mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
      destruct Hc as [Hc|Hc]; [apply Z.leb_gt in Hc | apply Z.ltb_ge in Hc].
      - rewrite <- (Z.mod_add (a - d) 1 (2 ^ 32)) by lia. rewrite Z.mod_small by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    rewrite Hn. reflexivity.
Qed.

Print Assumptions word_copy.

(** * Stabilité hors de la zone d'écriture [[lo,hi)] : mémoire et octets exécutables inchangés ailleurs. *)
Definition Stable (m0 m : mem32) (x0 x : XAddrs) (lo hi : Z) : Prop :=
  (forall a, 0 <= a < 2 ^ 32 -> ~ (lo <= a < hi) -> map.get m (W a) = map.get m0 (W a)) /\
  (forall a, 0 <= a < 2 ^ 32 -> ~ (lo <= a < hi) -> isXAddr1B (W a) x = isXAddr1B (W a) x0).

Lemma Stable_refl m0 x0 lo hi : Stable m0 m0 x0 x0 lo hi.
Proof. split; intros; reflexivity. Qed.

Lemma load_stable m0 m x0 x lo hi p : Stable m0 m x0 x lo hi -> 0 <= p -> p + 4 <= 2 ^ 32 -> (p + 4 <= lo \/ hi <= p) ->
  Memory.load_Z m (W p) 4 = Memory.load_Z m0 (W p) 4.
Proof.
  intros [Hm _] Hp Hp4 Hz. unfold Map.Memory.load_Z, Map.Memory.load_bytes.
  replace (List.map (map.get m) (Map.Memory.footprint (W p) 4)) with (List.map (map.get m0) (Map.Memory.footprint (W p) 4)); [reflexivity|].
  apply List.map_ext_in. intros x' Hin. unfold Map.Memory.footprint in Hin.
  apply List.in_map_iff in Hin as (i & <- & Hi). apply List.in_seq in Hi.
  replace (Zmod.add (W p) (bits.of_Z 32 (Z.of_nat i))) with (W (p + Z.of_nat i)) by (unfold W; rewrite Zmod.of_Z_add; reflexivity).
  symmetry. apply Hm; lia.
Qed.

Lemma xaddr4_stable m0 m x0 x lo hi p : Stable m0 m x0 x lo hi -> 0 <= p -> p + 4 <= 2 ^ 32 -> (p + 4 <= lo \/ hi <= p) ->
  isXAddr4B (W p) x = isXAddr4B (W p) x0.
Proof.
  intros [_ Hx] Hp Hp4 Hz. unfold isXAddr4B.
  replace (Zmod.add (W p) 1) with (W (p + 1)) by (unfold W; rewrite Zmod.of_Z_add; reflexivity).
  replace (Zmod.add (W p) 2) with (W (p + 2)) by (unfold W; rewrite Zmod.of_Z_add; reflexivity).
  replace (Zmod.add (W p) 3) with (W (p + 3)) by (unfold W; rewrite Zmod.of_Z_add; reflexivity).
  rewrite (Hx p), (Hx (p + 1)), (Hx (p + 2)), (Hx (p + 3)); try lia; reflexivity.
Qed.

(** Une instruction du code (hors de la zone d'écriture) reste lisible et exécutable. *)
Lemma FetchAt_stable m0 m x0 x lo hi p i : Stable m0 m x0 x lo hi -> 0 <= p -> p + 4 <= 2 ^ 32 -> (p + 4 <= lo \/ hi <= p) ->
  FetchAt m0 x0 (W p) i -> FetchAt m x (W p) i.
Proof.
  intros Hs Hp Hp4 Hz (Hx & z & Hl & Hd). split.
  - rewrite (xaddr4_stable m0 m x0 x lo hi p Hs Hp Hp4 Hz). exact Hx.
  - exists z. split; [|exact Hd]. exact (eq_trans (load_stable m0 m x0 x lo hi p Hs Hp Hp4 Hz) Hl).
Qed.
Print Assumptions FetchAt_stable.

Lemma isXAddr1B_remove (b a : bits 32) xs : Zmod.eqb a b = false -> isXAddr1B b (removeXAddr a xs) = isXAddr1B b xs.
Proof.
  intros Hab. unfold isXAddr1B, removeXAddr. induction xs as [|a' xs IH]; [reflexivity|].
  cbn [List.filter List.find].
  destruct (Zmod.eqb a a') eqn:E1; cbn [negb].
  - apply Zmod.eqb_eq in E1. subst a'.
    destruct (Zmod.eqb b a) eqn:E2; [|exact IH].
    apply Zmod.eqb_eq in E2. subst b. rewrite Zmod.eqb_refl in Hab. discriminate.
  - cbn [List.find]. destruct (Zmod.eqb b a'); [reflexivity | exact IH].
Qed.

Lemma W_k d k : W (d + k) = Zmod.add (W d) (Zmod.of_Z (2 ^ 32) k).
Proof. unfold W. rewrite Zmod.of_Z_add. reflexivity. Qed.

Lemma inv4 d (x : XAddrs) : riscv.Spec.Primitives.invalidateWrittenXAddrs 4 (Zmod.add (W d) (W 0)) x =
  removeXAddr (W d) (removeXAddr (W (d + 1)) (removeXAddr (W (d + 2)) (removeXAddr (W (d + 3)) x))).
Proof.
  rewrite W_zero. cbn [riscv.Spec.Primitives.invalidateWrittenXAddrs].
  assert (E : forall k : Z, W (d + k) = Zmod.add (W d) (Zmod.of_Z (2 ^ 32) k)) by (intros; apply W_k).
  replace (Zmod.add (W d) Zmod.zero) with (W d) by ring.
  replace (Zmod.add (Zmod.add (Zmod.add (W d) 1) 1) 1) with (W (d + 3)) by (rewrite E; change (Zmod.of_Z (2 ^ 32) 3) with (3 : bits 32)%Zmod; ring).
  replace (Zmod.add (Zmod.add (W d) 1) 1) with (W (d + 2)) by (rewrite E; change (Zmod.of_Z (2 ^ 32) 2) with (2 : bits 32)%Zmod; ring).
  replace (Zmod.add (W d) 1) with (W (d + 1)) by (rewrite E; change (Zmod.of_Z (2 ^ 32) 1) with (1 : bits 32)%Zmod; ring).
  reflexivity.
Qed.

Lemma Stable_store m0 m m' x0 x lo hi d : Stable m0 m x0 x lo hi -> lo <= d -> d + 4 <= hi -> hi <= 2 ^ 32 -> 0 <= lo ->
  (forall a, 0 <= a < 2 ^ 32 -> ~ (d <= a < d + 4) -> map.get m' (W a) = map.get m (W a)) ->
  Stable m0 m' x0 (riscv.Spec.Primitives.invalidateWrittenXAddrs 4 (Zmod.add (W d) (W 0)) x) lo hi.
Proof.
  intros [Hm Hx] H1 H2 H3 H4 Hm'. split.
  - intros a Ha Hn. rewrite Hm' by lia. apply Hm; assumption.
  - intros a Ha Hn. rewrite inv4.
    assert (Hne : forall k, 0 <= k < 4 -> Zmod.eqb (W (d + k)) (W a) = false).
    { intros k Hk. rewrite W_eqb by lia. apply Z.eqb_neq. lia. }
    assert (H0 : Zmod.eqb (W d) (W a) = false) by (replace d with (d + 0) at 1 by lia; apply Hne; lia).
    rewrite (isXAddr1B_remove (W a) (W d) _ H0), (isXAddr1B_remove (W a) (W (d + 1)) _ (Hne 1 ltac:(lia))),
      (isXAddr1B_remove (W a) (W (d + 2)) _ (Hne 2 ltac:(lia))), (isXAddr1B_remove (W a) (W (d + 3)) _ (Hne 3 ltac:(lia))).
    apply Hx; assumption.
Qed.
Print Assumptions Stable_store.
