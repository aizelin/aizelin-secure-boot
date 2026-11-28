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
