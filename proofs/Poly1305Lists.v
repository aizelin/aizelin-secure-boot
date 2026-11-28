(** Découpage en blocs de 16 octets : [A.chunk 16] se calcule bloc par bloc (pour la boucle de [p1305_blocks]). *)
From Stdlib Require Import ZArith List Lia.
From AizelinSB Require ChaCha20 Poly1305.
Import ListNotations.
Module A := AizelinSB.ChaCha20.
Module P := AizelinSB.Poly1305.


Lemma chunks_nil' k F : A.chunks k F ([] : list Z) = [].
Proof. destruct F; reflexivity. Qed.

Lemma chunks_stable k : (0 < k)%nat -> forall F1 F2 (l : list Z),
  (length l <= F1)%nat -> (length l <= F2)%nat -> A.chunks k F1 l = A.chunks k F2 l.
Proof.
  intro Hk. induction F1 as [|F1 IH]; intros F2 l H1 H2.
  - destruct l; [|cbn in H1; lia]. rewrite !chunks_nil'. reflexivity.
  - destruct l as [|x l'].
    + rewrite !chunks_nil'. reflexivity.
    + destruct F2 as [|F2]; [cbn in H2; lia|].
      cbn [A.chunks]. f_equal. apply IH; rewrite length_skipn; cbn [length] in *; lia.
Qed.

Lemma chunk_cons k (l : list Z) : (0 < k)%nat -> l <> [] ->
  A.chunk k l = firstn k l :: A.chunk k (skipn k l).
Proof.
  intros Hk Hne. unfold A.chunk. destruct l as [|x l']; [congruence|].
  cbn [length A.chunks]. f_equal. apply chunks_stable; [exact Hk| | ]; rewrite length_skipn; cbn [length]; lia.
Qed.

Definition acc_step (r : Z) (acc : Z) (b : list Z) : Z := ((acc + P.block_value b) * r) mod P.p1305.

Lemma acc_fold_cons r a l :
  (0 < length l)%nat -> fold_left (acc_step r) (A.chunk 16 l) a
  = fold_left (acc_step r) (A.chunk 16 (skipn 16 l)) (acc_step r a (firstn 16 l)).
Proof.
  intro H. rewrite chunk_cons by (first [lia | (intro E; subst; cbn in H; lia)]). reflexivity.
Qed.

Section AddC.
Local Open Scope Z_scope.
(** Addition octet par octet avec retenue (pour [p1305_finish]) : [addc a s c] = octets de [a + s + c]. *)
Fixpoint addc (a s : list Z) (c : Z) : list Z :=
  match a, s with
  | x :: a', y :: s' => ((x + y + c) mod 256) :: addc a' s' ((x + y + c) / 256)
  | _, _ => []
  end.

Fixpoint carryc (a s : list Z) (c : Z) : Z :=
  match a, s with
  | x :: a', y :: s' => carryc a' s' ((x + y + c) / 256)
  | _, _ => c
  end.

Lemma addc_snoc a s x y c : length a = length s ->
  addc (a ++ [x]) (s ++ [y]) c = addc a s c ++ [(x + y + carryc a s c) mod 256].
Proof.
  revert s c. induction a as [|u a IH]; intros [|v s] c H; cbn in H; try lia.
  - cbn. reflexivity.
  - cbn [app addc carryc]. rewrite IH by lia. reflexivity.
Qed.

Lemma carryc_snoc a s x y c : length a = length s ->
  carryc (a ++ [x]) (s ++ [y]) c = (x + y + carryc a s c) / 256.
Proof.
  revert s c. induction a as [|u a IH]; intros [|v s] c H; cbn in H; try lia.
  - cbn. reflexivity.
  - cbn [app carryc]. rewrite IH by lia. reflexivity.
Qed.

Lemma length_addc a s c : length a = length s -> length (addc a s c) = length a.
Proof.
  revert s c. induction a as [|u a IH]; intros [|v s] c H; cbn in H; try lia; cbn; [reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.

Lemma addc_Z_to_le a s c : length a = length s -> 0 <= c ->
  (forall x, In x a -> 0 <= x < 256) -> (forall x, In x s -> 0 <= x < 256) ->
  addc a s c = A.Z_to_le (A.le_to_Z a + A.le_to_Z s + c) (length a).
Proof.
  revert s c. induction a as [|u a IH]; intros [|v s] c H Hc Ha Hs; cbn in H; try lia.
  - reflexivity.
  - cbn [addc length A.Z_to_le A.le_to_Z].
    pose proof (Ha u (or_introl eq_refl)). pose proof (Hs v (or_introl eq_refl)).
    assert (E : u + 256 * A.le_to_Z a + (v + 256 * A.le_to_Z s) + c = (u + v + c) + (A.le_to_Z a + A.le_to_Z s) * 256) by lia.
    rewrite E. rewrite Z.mod_add by lia. rewrite Z.div_add by lia. f_equal.
    rewrite (IH s ((u + v + c) / 256)); [ | lia | | | ].
    + replace (A.le_to_Z a + A.le_to_Z s + (u + v + c) / 256) with ((u + v + c) / 256 + (A.le_to_Z a + A.le_to_Z s)) by lia. reflexivity.
    + apply Z.div_pos; lia.
    + intros x Hx; apply Ha; right; exact Hx.
    + intros x Hx; apply Hs; right; exact Hx.
Qed.

Lemma le_Z_to_le n : forall x, A.le_to_Z (A.Z_to_le x n) = x mod 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|n IH]; intro x; cbn [A.Z_to_le A.le_to_Z].
  - cbn. rewrite Z.mod_1_r. reflexivity.
  - rewrite IH. replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    rewrite (Z.rem_mul_r x 256 (2 ^ (8 * Z.of_nat n))) by (try lia; apply Z.pow_pos_nonneg; lia).
    reflexivity.
Qed.

Lemma firstn_Z_to_le k : forall n x, (k <= n)%nat -> firstn k (A.Z_to_le x n) = A.Z_to_le x k.
Proof.
  induction k as [|k IH]; intros n x H; [reflexivity|].
  destruct n as [|n]; [lia|]. cbn [A.Z_to_le firstn]. rewrite IH by lia. reflexivity.
Qed.

Lemma Z_to_le_congr n : forall x y, (2 ^ (8 * Z.of_nat n) | x - y) -> A.Z_to_le x n = A.Z_to_le y n.
Proof.
  induction n as [|n IH]; intros x y [k Hk]; [reflexivity|].
  cbn [A.Z_to_le].
  replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) in Hk by lia.
  rewrite Z.pow_add_r in Hk by lia. change (2 ^ 8) with 256 in Hk.
  assert (Hx : x = y + (k * 2 ^ (8 * Z.of_nat n)) * 256) by lia.
  rewrite Hx. rewrite Z.mod_add by lia. rewrite Z.div_add by lia. f_equal.
  apply IH. exists k. lia.
Qed.

Lemma tag_bytes (ua S : Z) : A.Z_to_le (ua mod 2 ^ (8 * Z.of_nat 16) + S + 0) 16 = A.Z_to_le (ua + S) 16.
Proof.
  apply Z_to_le_congr. exists (- (ua / 2 ^ (8 * Z.of_nat 16))).
  pose proof (Z.div_mod ua (2 ^ (8 * Z.of_nat 16)) ltac:(apply Z.pow_nonzero; lia)). nia.
Qed.

Lemma in_Z_to_le n : forall x y, In y (A.Z_to_le x n) -> 0 <= y < 256.
Proof.
  induction n as [|n IH]; intros x y H; cbn [A.Z_to_le In] in H; [contradiction|].
  destruct H as [<-|H]; [apply Z.mod_pos_bound; lia | eapply IH; exact H].
Qed.
End AddC.
