(** Jalon 1 : [spec/Poly1305.v] égale le [poly1305] de fiat-crypto (RupicolaCrypto/Spec.v), dont le fichier dit « TODO: prove equivalent ». *)
From Stdlib Require Import ZArith List Lia Zmod.
Require Import coqutil.Byte coqutil.Word.LittleEndianList coqutil.Datatypes.List.
Require Crypto.Bedrock.End2End.RupicolaCrypto.Spec.
From AizelinSB Require ChaCha20 Poly1305.
From AizelinSBProofs Require Import ChaChaBridge.
Import ListNotations.
Open Scope Z_scope.
Module F := Crypto.Bedrock.End2End.RupicolaCrypto.Spec.
Module A := AizelinSB.ChaCha20.
Module P := AizelinSB.Poly1305.

(** [chunk] de coqutil (sur des octets) et [A.chunk] (sur des [Z]) coïncident. *)
Lemma chunks_nil k f : A.chunks k f ([] : list Z) = [].
Proof. destruct f; reflexivity. Qed.

Lemma chunk_unfold k (l : list byte) : (0 < k)%nat -> (k < length l)%nat ->
  chunk k l = firstn k l :: chunk k (skipn k l).
Proof.
  intros Hk Hl.
  transitivity (chunk k (firstn k l ++ skipn k l)); [rewrite firstn_skipn; reflexivity|].
  apply chunk_app_chunk; [lia | rewrite length_firstn; lia].
Qed.

Lemma chunks_eq k : (0 < k)%nat -> forall f (l : list byte), (length l <= f)%nat ->
  A.chunks k f (map bz l) = map (map bz) (chunk k l).
Proof.
  intro Hk. induction f as [|f IH]; intros l Hl.
  - destruct l; [reflexivity | cbn in Hl; lia].
  - destruct l as [|x l']; [reflexivity|].
    set (l := x :: l') in *.
    assert (Hne : l <> []) by discriminate.
    assert (Hmap : map bz l = bz x :: map bz l') by reflexivity.
    rewrite Hmap. cbn [A.chunks]. rewrite <- Hmap.
    rewrite firstn_map, skipn_map.
    destruct (Nat.le_gt_cases (length l) k) as [Hle | Hgt].
    + rewrite (chunk_small k l) by (split; [subst l; cbn; lia | exact Hle]).
      rewrite firstn_all2 by exact Hle. rewrite skipn_all2 by exact Hle.
      cbn [map]. rewrite chunks_nil. reflexivity.
    + rewrite (chunk_unfold k l) by assumption.
      cbn [map]. f_equal. apply IH. rewrite length_skipn. subst l. cbn [length] in *. lia.
Qed.

Lemma chunk_eq k (l : list byte) : (0 < k)%nat -> A.chunk k (map bz l) = map (map bz) (chunk k l).
Proof. intro Hk. unfold A.chunk. rewrite length_map. apply chunks_eq; [exact Hk | lia]. Qed.

Lemma lor_shiftl x y s : 0 <= s -> 0 <= x < 2^s -> 0 <= y -> Z.lor x (Z.shiftl y s) = x + y * 2^s.
Proof.
  intros Hs Hx Hy.
  assert (Hl : Z.land x (Z.shiftl y s) = 0).
  { apply Z.bits_inj_0. intro n. rewrite Z.land_spec.
    destruct (Z.lt_ge_cases n s) as [H | H].
    - destruct (Z.lt_ge_cases n 0) as [H0 | H0].
      + rewrite (Z.testbit_neg_r x n H0). reflexivity.
      + rewrite Z.shiftl_spec_low by lia. apply Bool.andb_false_r.
    - rewrite <- (Z.mod_small x (2^s)) by lia.
      rewrite Z.mod_pow2_bits_high by lia. reflexivity. }
  pose proof (Z.add_lor_land x (Z.shiftl y s)) as E.
  assert (Hs' : Z.shiftl y s = y * 2^s) by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  rewrite Hl in E. remember (Z.shiftl y s) as t. lia.
Qed.

Lemma block_val (n : list byte) : le_combine (n ++ [Byte.x01]) = P.block_value (map bz n).
Proof.
  rewrite le_combine_app, le_combine_1.
  unfold P.block_value. rewrite length_map, le_combine_bz.
  pose proof (le_combine_bound n) as [H0 H1].
  change (byte.unsigned Byte.x01) with 1.
  replace (Z.of_nat (length n) * 8) with (8 * Z.of_nat (length n)) by lia.
  rewrite lor_shiftl by lia. lia.
Qed.

Lemma fold_eq (r : Zmod (2^130-5)) (l : list (list byte)) (a : Zmod (2^130-5)) :
  Zmod.unsigned (fold_left (fun a n => ((a + Zmod.of_Z (2^130-5) (le_combine (n ++ [Byte.x01]))) * r)%Zmod) l a)
  = fold_left (fun acc b => ((acc + P.block_value b) * Zmod.unsigned r) mod P.p1305) (map (map bz) l) (Zmod.unsigned a).
Proof.
  revert a. induction l as [|n l IH]; intro a; [reflexivity|].
  cbn [fold_left map]. rewrite IH. f_equal.
  rewrite Zmod.unsigned_mul, Zmod.unsigned_add, Zmod.unsigned_of_Z, block_val.
  unfold P.p1305.
  rewrite Z.add_mod_idemp_r, Z.mul_mod_idemp_l by lia.
  reflexivity.
Qed.

Lemma land_mask_lt a : 0 <= a -> 0 <= Z.land a P.clamp_mask < P.p1305.
Proof.
  intro Ha. split; [apply Z.land_nonneg; right; vm_compute; discriminate|].
  assert (Hm : Z.log2 P.clamp_mask = 123) by (vm_compute; reflexivity).
  assert (Hp : 2^124 < P.p1305) by (vm_compute; reflexivity).
  destruct (Z.eq_dec (Z.land a P.clamp_mask) 0) as [H0 | Hn0].
  - rewrite H0. vm_compute. reflexivity.
  - assert (Hpos : 0 < Z.land a P.clamp_mask) by (pose proof (Z.land_nonneg a P.clamp_mask); lia).
    pose proof (Z.log2_land a P.clamp_mask Ha ltac:(vm_compute; discriminate)) as Hl.
    assert (Hlt : Z.log2 (Z.land a P.clamp_mask) < 124) by (pose proof (Z.le_min_r (Z.log2 a) (Z.log2 P.clamp_mask)); lia).
    apply Z.log2_lt_pow2 in Hlt; [lia | exact Hpos].
Qed.

Theorem poly1305_bridge key m :
  length key = 32%nat ->
  map bz (F.poly1305 key m) = P.poly1305 (map bz key) (map bz m).
Proof.
  intro Hk.
  unfold F.poly1305, P.poly1305, P.poly1305_acc, P.poly1305_r, P.poly1305_s. cbv zeta.
  rewrite bz_split.
  rewrite (chunk_eq 16 m) by lia.
  f_equal.
  set (r := Zmod.of_Z _ _).
  pose proof (fold_eq r (chunk 16 m) 0%Zmod) as H.
  assert (Hur : Zmod.unsigned r = Z.land (A.le_to_Z (firstn 16 (map bz key))) P.clamp_mask).
  { subst r. rewrite Zmod.unsigned_of_Z, firstn_map, le_combine_bz.
    pose proof (le_combine_bound (firstn 16 key)) as Hb.
    pose proof (land_mask_lt _ (proj1 Hb)) as Hl. unfold P.p1305 in *.
    apply Z.mod_small. exact Hl. }
  rewrite Hur in H.
  rewrite H. rewrite skipn_map, le_combine_bz. 
  change (Zmod.unsigned 0%Zmod) with 0.
  reflexivity.
Qed.

Print Assumptions poly1305_bridge.
