(** Jalon 6a (iii), MOK de [s_call], étape (1) : cadre point à point de la chaîne de copies de [boot0]. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties coqutil.Word.Properties.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
From AizelinSBProofs Require Import Boot0Isa Boot0Steps Boot0Loop Boot0Copy Boot0Inst Boot0Inst3 Boot0Bytes Boot0Final.
Open Scope Z_scope.
Local Existing Instance Boot0Copy.mem32.
Local Existing Instance Boot0Copy.mem32_ok.
Local Arguments W : simpl never.
Local Arguments map.get : simpl never.

Lemma copy_ptwise m m' s d n a : CopyProp m m' s d n -> 0 <= a < 2 ^ 32 -> ~ (d <= a < d + 4 * n) ->
  map.get m' (W a) = map.get m (W a).
Proof.
  intros H Ha Hn. rewrite (H a Ha).
  assert (R : ((d <=? a) && (a <? d + 4 * n))%bool = false) by (apply rng_f; lia).
  rewrite R. reflexivity.
Qed.

Lemma copyS_ptwise l : forall m0 m m' d a, CopyS m m' d l -> SegsOK m0 d l -> 0 <= a < 2 ^ 32 ->
  ~ (d <= a < d + sumlen l) -> map.get m' (W a) = map.get m (W a).
Proof.
  induction l as [|(lo, len) r IH]; intros m0 m m' d a HC HO Ha Hn.
  - cbn in HC. subst. reflexivity.
  - cbn [CopyS] in HC. destruct HC as (m1 & C1 & C2). cbn [SegsOK] in HO.
    destruct HO as (Hlo & Hlen & Hm4 & Hhi & Hz & Hd1 & Hd2 & Hsrc & HO).
    pose proof (sumlen_nn m0 r _ HO) as Hs. cbn [sumlen] in Hn.
    assert (Hn2 : ~ (d + len <= a < d + len + sumlen r)) by lia.
    rewrite (IH m0 m1 m' (d + len) a C2 HO Ha Hn2).
    assert (Hq : 4 * (len / 4) = len) by lia.
    assert (Hn1 : ~ (d <= a < d + 4 * (len / 4))) by lia.
    exact (copy_ptwise m m1 lo d (len / 4) a C1 Ha Hn1).
Qed.

Lemma chain_ptwise m0 m1 m2 m3 m4 m' n L : 0 <= n ->
  Chain m0 m1 m2 m3 m4 m' n L -> SegsOK m0 (Boot0.PBUF + 64 + 4 + 8 * n) L ->
  forall a, 0 <= a < 2 ^ 32 ->
    ~ (16384 + 1968 <= a < 16384 + 1968 + 640) ->
    ~ (Boot0.PBUF <= a < Boot0.PBUF + 64 + 4 + 8 * n + sumlen L) ->
    ~ (Boot0.PS <= a < Boot0.PS + 32) ->
    map.get m' (W a) = map.get m0 (W a).
Proof.
  intros Hn (C1 & C2 & C3 & C4 & C5) HO a Ha Z1 Z2 Z3.
  pose proof (sumlen_nn m0 L _ HO) as Hs.
  rewrite (copyS_ptwise L m0 m4 m' _ a C5 HO Ha ltac:(lia)).
  rewrite (copy_ptwise m3 m4 _ _ _ a C4 Ha ltac:(lia)).
  rewrite (copy_ptwise m2 m3 _ _ _ a C3 Ha ltac:(lia)).
  rewrite (copy_ptwise m1 m2 _ _ _ a C2 Ha ltac:(lia)).
  exact (copy_ptwise m0 m1 _ _ _ a C1 Ha ltac:(lia)).
Qed.
Print Assumptions chain_ptwise.
