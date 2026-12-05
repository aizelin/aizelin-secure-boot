(** Jalon 6a (iii), fin : les copies de [boot0] vues comme égalités de listes d'octets (mémoire extensionnelle). *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties coqutil.Word.Properties.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
From AizelinSBProofs Require Import Boot0Isa Boot0Steps Boot0Loop Boot0Copy Boot0Inst Boot0Inst3.
Open Scope Z_scope.
Local Existing Instance Boot0Copy.mem32.
Local Existing Instance Boot0Copy.mem32_ok.
Local Arguments W : simpl never.
Local Arguments map.get : simpl never.

Fixpoint bytesN (m : mem32) (s : Z) (n : nat) : list (option Init.Byte.byte) :=
  match n with O => [] | Datatypes.S n => map.get m (W s) :: bytesN m (s + 1) n end.
Definition bytesZ (m : mem32) (s n : Z) := bytesN m s (Z.to_nat n).

Lemma bytesN_app m a b : forall s, bytesN m s (a + b) = bytesN m s a ++ bytesN m (s + Z.of_nat a) b.
Proof.
  induction a as [|a IH]; intros s; cbn [bytesN Nat.add].
  - replace (s + Z.of_nat 0) with s by (cbn; lia). reflexivity.
  - rewrite IH. cbn [List.app]. replace (s + Z.of_nat (Datatypes.S a)) with (s + 1 + Z.of_nat a) by (rewrite Nat2Z.inj_succ; lia). reflexivity.
Qed.

Lemma bytesZ_app m s a b : 0 <= a -> 0 <= b -> bytesZ m s (a + b) = bytesZ m s a ++ bytesZ m (s + a) b.
Proof.
  intros Ha Hb. unfold bytesZ. rewrite Z2Nat.inj_add by lia. rewrite bytesN_app.
  rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma bytesN_ext m1 m2 n : forall s1 s2, (forall i, 0 <= i < Z.of_nat n -> map.get m1 (W (s1 + i)) = map.get m2 (W (s2 + i))) ->
  bytesN m1 s1 n = bytesN m2 s2 n.
Proof.
  induction n as [|n IH]; intros s1 s2 H; cbn [bytesN]; [reflexivity|].
  f_equal.
  - specialize (H 0 ltac:(rewrite Nat2Z.inj_succ; lia)). replace (s1 + 0) with s1 in H by lia. replace (s2 + 0) with s2 in H by lia. exact H.
  - apply IH. intros i Hi. specialize (H (i + 1) ltac:(rewrite Nat2Z.inj_succ; lia)).
    replace (s1 + (i + 1)) with (s1 + 1 + i) in H by lia. replace (s2 + (i + 1)) with (s2 + 1 + i) in H by lia. exact H.
Qed.

Lemma bytesZ_ext m1 m2 s1 s2 n : (forall i, 0 <= i < n -> map.get m1 (W (s1 + i)) = map.get m2 (W (s2 + i))) ->
  bytesZ m1 s1 n = bytesZ m2 s2 n.
Proof.
  intros H. unfold bytesZ. apply bytesN_ext. intros i Hi.
  destruct (Z_le_gt_dec 0 n) as [Hn|Hn].
  - rewrite Z2Nat.id in Hi by lia. apply H; lia.
  - destruct n as [|q|q]; cbn in Hi; lia.
Qed.

Lemma copy_bytes m m' s d n : CopyProp m m' s d n -> 0 <= d -> d + 4 * n <= 2 ^ 32 -> 0 <= n ->
  bytesZ m' d (4 * n) = bytesZ m s (4 * n).
Proof.
  intros H Hd1 Hd2 Hn. apply bytesZ_ext. intros i Hi.
  rewrite (H (d + i) ltac:(lia)).
  assert (R : ((d <=? d + i) && (d + i <? d + 4 * n))%bool = true) by (apply rng; lia).
  rewrite R. f_equal. f_equal. lia.
Qed.

Lemma copy_frame m m' s d n d' k : CopyProp m m' s d n -> (d' + k <= d \/ d + 4 * n <= d') -> 0 <= d' -> d' + k <= 2 ^ 32 ->
  bytesZ m' d' k = bytesZ m d' k.
Proof.
  intros H Hd Hd1 Hd2. apply bytesZ_ext. intros i Hi.
  rewrite (H (d' + i) ltac:(lia)).
  assert (R : ((d <=? d' + i) && (d' + i <? d + 4 * n))%bool = false) by (apply rng_f; lia).
  rewrite R. reflexivity.
Qed.

(** Destinations de [CopyS] : [[d, d + sumlen l)] ; octets avant [d] inchangés. *)
Lemma copyS_frame l : forall m0 m m' d e k, CopyS m m' d l -> SegsOK m0 d l -> 0 <= e -> e + k <= d -> d <= 2 ^ 32 ->
  bytesZ m' e k = bytesZ m e k.
Proof.
  induction l as [|(lo, len) r IH]; intros m0 m m' d e k HC HO He1 He2 Hd.
  - cbn in HC. subst. reflexivity.
  - cbn [CopyS] in HC. destruct HC as (m1 & C1 & C2). cbn [SegsOK] in HO.
    destruct HO as (Hlo & Hlen & Hm4 & Hhi & Hz & Hd1 & Hd2 & Hsrc & HO).
    rewrite (IH m0 m1 m' (d + len) e k C2 HO He1 ltac:(lia) ltac:(lia)).
    assert (Z1 : e + k <= d) by lia. exact (copy_frame m m1 lo d (len / 4) e k C1 (or_introl Z1) He1 ltac:(lia)).
Qed.

Lemma copyS_src m1 m s d n : forall r m0 d', SegsOK m0 d' r -> CopyProp m m1 s d n -> 16384 <= d -> d + 4 * n <= 32768 ->
  List.map (fun p : Z * Z => bytesZ m1 (fst p) (snd p)) r = List.map (fun p : Z * Z => bytesZ m (fst p) (snd p)) r.
Proof.
  induction r as [|(lo, len) r IH]; intros m0 d' HO C Hd1 Hd2; [reflexivity|].
  cbn [SegsOK] in HO. destruct HO as (Hlo & Hlen & Hm4 & Hhi & Hz & Hdd1 & Hdd2 & Hsrc & HO).
  cbn [List.map fst snd]. f_equal.
  - assert (Z1 : lo + len <= d \/ d + 4 * n <= lo) by lia. exact (copy_frame m m1 s d n lo len C Z1 Hlo ltac:(lia)).
  - exact (IH m0 (d' + len) HO C Hd1 Hd2).
Qed.

Lemma sumlen_nn m0 : forall r d, SegsOK m0 d r -> 0 <= sumlen r.
Proof.
  induction r as [|(a, b) r IH]; intros d HO; cbn [sumlen]; [lia|].
  destruct HO as (_ & H & _ & _ & _ & _ & _ & _ & HO). specialize (IH _ HO). lia.
Qed.

Lemma copyS_bytes l : forall m0 m m' d, CopyS m m' d l -> SegsOK m0 d l -> 
  bytesZ m' d (sumlen l) = concat (List.map (fun p : Z * Z => bytesZ m (fst p) (snd p)) l).
Proof.
  induction l as [|(lo, len) r IH]; intros m0 m m' d HC HO.
  - cbn in HC. subst. reflexivity.
  - cbn [CopyS] in HC. destruct HC as (m1 & C1 & C2). pose proof HO as HO0. cbn [SegsOK] in HO.
    destruct HO as (Hlo & Hlen & Hm4 & Hhi & Hz & Hd1 & Hd2 & Hsrc & HO).
    assert (Hs : 0 <= sumlen r) by exact (sumlen_nn m0 r _ HO).
    cbn [sumlen List.map concat fst snd].
    rewrite (bytesZ_app m' d len (sumlen r)) by lia.
    assert (Hd3 : d + len <= 32768) by lia.
    pose proof (IH m0 m1 m' (d + len) C2 HO) as IH1.
    rewrite IH1.
    rewrite (copyS_src m1 m lo d (len / 4) r m0 (d + len) HO C1 Hd1 ltac:(lia)).
    f_equal.
    rewrite (copyS_frame r m0 m1 m' (d + len) d len C2 HO) by lia.
    pose proof (copy_bytes m m1 lo d (len / 4) C1 ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
    replace (4 * (len / 4)) with len in Hc by lia. rewrite Hc. reflexivity.
Qed.
Print Assumptions copyS_bytes.
