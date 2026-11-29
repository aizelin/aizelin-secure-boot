(** [chacha20_encrypt] se calcule bloc par bloc : [H(c, m) = (m[0..64) xor bloc(c)) ++ H(c+1, m[64..))]. *)
From Stdlib Require Import ZArith List Lia.
From AizelinSB Require Import ChaCha20.
From AizelinSBProofs Require Import Poly1305Lists ChaChaBridge.
Import ListNotations.
Open Scope Z_scope.
Module A := AizelinSB.ChaCha20.

Lemma length_Z_to_le_l n x : length (A.Z_to_le x n) = n.
Proof. revert x; induction n; intro x; [reflexivity|]. cbn. f_equal. apply IHn. Qed.

Lemma iter_len n st : length st = 16%nat -> length (Nat.iter n A.double_round st) = 16%nat.
Proof. intro H. induction n as [|n IH]; [exact H|]. rewrite Nat.iter_succ. apply ChaChaBridge.double_round_len. exact IH. Qed.

Lemma block_len (key : list Z) c (nonce : list Z) : length key = 32%nat -> length nonce = 12%nat -> length (A.chacha20_block key c nonce) = 64%nat.
Proof.
  intros Hk Hn.
  assert (Hst : length (A.chacha_init key c nonce) = 16%nat).
  { do 32 (destruct key as [|?k key]; [cbn in Hk; discriminate|]). destruct key; [|cbn in Hk; discriminate].
    do 12 (destruct nonce as [|?n nonce]; [cbn in Hn; discriminate|]). destruct nonce; [|cbn in Hn; discriminate].
    unfold A.chacha_init, A.sigma, A.chunk. cbn. reflexivity. }
  unfold A.chacha20_block. 
    assert (Hss : length (Nat.iter 10 A.double_round (A.chacha_init key c nonce)) = 16%nat) by (apply iter_len; exact Hst).
  set (ss := Nat.iter 10 A.double_round (A.chacha_init key c nonce)) in *.
  set (st := A.chacha_init key c nonce) in *.
  assert (Hcm : length (map (fun '(s, t) => A.add32 s t) (combine ss st)) = 16%nat) by (rewrite length_map, length_combine; lia).
  set (ws := map (fun '(s, t) => A.add32 s t) (combine ss st)) in *.
  clearbody ws. 
  assert (Hfm : forall (l : list Z), length (flat_map (fun x => A.Z_to_le x 4) l) = (4 * length l)%nat).
  { induction l as [|x l IH]; cbn [flat_map length]; [reflexivity|]. rewrite length_app, IH, length_Z_to_le_l. lia. }
  rewrite Hfm, Hcm. reflexivity.
Qed.

Lemma length_xor_bytes' P Q : (length P <= length Q)%nat -> length (A.xor_bytes P Q) = length P.
Proof. revert Q. induction P as [|u P IH]; intros Q H; [destruct Q; reflexivity|]. destruct Q as [|v Q]; cbn in H; [lia|]. cbn. rewrite IH by lia. reflexivity. Qed.

Section Enc.
  Variable key nonce : list Z.

  Definition F (c : Z) : nat * list Z -> list Z := fun '(i, b) => A.xor_bytes b (A.chacha20_block key (c + Z.of_nat i) nonce).

  Lemma shift_seq c (ch : list (list Z)) : forall s,
    flat_map (F c) (combine (seq (S s) (length ch)) ch) = flat_map (F (c + 1)) (combine (seq s (length ch)) ch).
  Proof.
    induction ch as [|b ch IH]; intro s; [reflexivity|].
    cbn [length seq combine flat_map]. unfold F at 1 3. rewrite Nat2Z.inj_succ.
    replace (c + Z.succ (Z.of_nat s)) with (c + 1 + Z.of_nat s) by lia. f_equal. apply IH.
  Qed.

  Lemma enc_F c m : A.chacha20_encrypt key c nonce m = flat_map (F c) (combine (seq 0 (length (A.chunk 64 m))) (A.chunk 64 m)).
  Proof. reflexivity. Qed.

  Lemma enc_cons c (m : list Z) : m <> [] ->
    A.chacha20_encrypt key c nonce m = (A.xor_bytes (firstn 64 m) (A.chacha20_block key c nonce) ++ A.chacha20_encrypt key (c + 1) nonce (skipn 64 m))%list.
  Proof.
    intro Hne. rewrite !enc_F.
    rewrite (chunk_cons 64 m ltac:(lia) Hne).
    cbn [length seq combine flat_map].
    rewrite (shift_seq c (A.chunk 64 (skipn 64 m)) 0). f_equal. unfold F at 1. cbn [fst snd]. rewrite Z.add_0_r. reflexivity.
  Qed.


  Hypothesis Hk : length key = 32%nat.
  Hypothesis Hn : length nonce = 12%nat.

  Lemma enc_nil c : A.chacha20_encrypt key c nonce [] = [].
  Proof. reflexivity. Qed.

  Lemma enc_len' : forall L (m : list Z) c, length m = L -> length (A.chacha20_encrypt key c nonce m) = L.
  Proof.
    intro L. induction L as [L IH] using lt_wf_ind; intros m c HL.
    destruct m as [|x m']; [cbn in HL; subst; reflexivity|].
    rewrite enc_cons by discriminate. rewrite length_app, length_xor_bytes'.
    - rewrite (IH (length (skipn 64 (x :: m'))) ltac:(rewrite length_skipn; cbn [length] in *; lia) (skipn 64 (x :: m')) (c + 1) eq_refl).
      rewrite length_firstn, length_skipn. cbn [length] in *. lia.
    - rewrite length_firstn, block_len by assumption. cbn [length]. lia.
  Qed.

  Lemma enc_len (m : list Z) c : length (A.chacha20_encrypt key c nonce m) = length m.
  Proof. apply enc_len'. reflexivity. Qed.

  Lemma enc_skip : forall j (m : list Z) c, (64 * j <= length m)%nat ->
    skipn (64 * j) (A.chacha20_encrypt key c nonce m) = A.chacha20_encrypt key (c + Z.of_nat j) nonce (skipn (64 * j) m).
  Proof.
    induction j as [|j IH]; intros m c H.
    - replace (64 * 0)%nat with 0%nat by lia. rewrite !skipn_O. replace (Z.of_nat 0) with 0 by reflexivity. rewrite Z.add_0_r. reflexivity.
    - assert (Hne : m <> []) by (intro E; subst; cbn in H; lia).
      rewrite enc_cons by exact Hne.
      set (X := A.xor_bytes (firstn 64 m) (A.chacha20_block key c nonce)).
      set (Y := A.chacha20_encrypt key (c + 1) nonce (skipn 64 m)).
      assert (HX : length X = 64%nat).
      { subst X. rewrite length_xor_bytes'; rewrite length_firstn; [lia | rewrite block_len by assumption; lia]. }
      replace (64 * S j)%nat with (64 * j + 64)%nat by lia.
      rewrite <- skipn_skipn. rewrite skipn_app, HX, Nat.sub_diag. rewrite (skipn_all2 X) by lia.
      rewrite app_nil_l, skipn_O. subst Y. rewrite IH by (rewrite length_skipn; lia).
      rewrite skipn_skipn. replace (64 * j + 64)%nat with (64 * S j)%nat by lia.
      replace (c + 1 + Z.of_nat j) with (c + Z.of_nat (S j)) by (rewrite Nat2Z.inj_succ; lia). reflexivity.
  Qed.

  Lemma enc_first64 c (m : list Z) : (64 <= length m)%nat ->
    firstn 64 (A.chacha20_encrypt key c nonce m) = A.xor_bytes (firstn 64 m) (A.chacha20_block key c nonce).
  Proof.
    intro H. assert (Hne : m <> []) by (intro E; subst; cbn in H; lia).
    rewrite enc_cons by exact Hne.
    assert (HX : length (A.xor_bytes (firstn 64 m) (A.chacha20_block key c nonce)) = 64%nat).
    { rewrite length_xor_bytes'; rewrite length_firstn; [lia | rewrite block_len by assumption; lia]. }
    rewrite firstn_app, HX, Nat.sub_diag, firstn_O, app_nil_r. apply firstn_all2. lia.
  Qed.

  Lemma enc_tail c (m : list Z) : m <> [] -> (length m <= 64)%nat ->
    A.chacha20_encrypt key c nonce m = A.xor_bytes m (A.chacha20_block key c nonce).
  Proof.
    intros Hne Hl. rewrite enc_cons by exact Hne. rewrite firstn_all2 by exact Hl. rewrite skipn_all2 by exact Hl.
    rewrite enc_nil. apply app_nil_r.
  Qed.
End Enc.

Lemma firstn_add_skipn {A} (a b : nat) (l : list A) : firstn (a + b) l = firstn a l ++ firstn b (skipn a l).
Proof.
  revert l. induction a as [|a IH]; intros l; [reflexivity|]. cbn [Nat.add firstn skipn app].
  destruct l as [|x l]; [rewrite firstn_nil; reflexivity|]. cbn [firstn skipn app]. f_equal. apply IH.
Qed.

Lemma xor_range (a b : Z) : 0 <= a < 256 -> 0 <= b < 256 -> 0 <= Z.lxor a b < 256.
Proof.
  intros Ha Hb. split; [apply Z.lxor_nonneg; lia|].
  destruct (Z.lt_ge_cases (Z.lxor a b) 256) as [H|H]; [exact H|exfalso].
  assert (Hpos : 0 < Z.lxor a b) by lia.
  pose proof (Z.bit_log2 _ Hpos) as Hbit.
  assert (Hk : 8 <= Z.log2 (Z.lxor a b)).
  { apply Z.log2_le_pow2; [exact Hpos | change (2^8) with 256; lia]. }
  rewrite Z.lxor_spec, (tb_small a _ ltac:(lia) Hk), (tb_small b _ ltac:(lia) Hk) in Hbit. discriminate.
Qed.

Lemma flat_range (l : list Z) : forall x, In x (flat_map (fun w => A.Z_to_le w 4) l) -> 0 <= x < 256.
Proof.
  intros x Hx. apply in_flat_map in Hx. destruct Hx as (w & _ & Hw). eapply in_Z_to_le. exact Hw.
Qed.

Lemma blk_range (ss st : list Z) : forall x, In x (flat_map (fun w => A.Z_to_le w 4) (map (fun '(s, t) => A.add32 s t) (combine ss st))) -> 0 <= x < 256.
Proof. intros x Hx. exact (flat_range _ x Hx). Qed.
Lemma block_form key c nonce : exists ss st, A.chacha20_block key c nonce = flat_map (fun w => A.Z_to_le w 4) (map (fun '(s, t) => A.add32 s t) (combine ss st)).
Proof. unfold A.chacha20_block. do 2 eexists. reflexivity. Qed.
Lemma block_range key c nonce : forall x, In x (A.chacha20_block key c nonce) -> 0 <= x < 256.
Proof. intros x Hx. destruct (block_form key c nonce) as (ss & st & E). rewrite E in Hx. exact (blk_range _ _ x Hx). Qed.

Lemma xor_bytes_range (P Q : list Z) : (forall x, In x P -> 0 <= x < 256) -> (forall x, In x Q -> 0 <= x < 256) ->
  forall x, In x (A.xor_bytes P Q) -> 0 <= x < 256.
Proof.
  revert Q. induction P as [|u P IH]; intros [|v Q] HP HQ x Hx; cbn in Hx; try contradiction.
  destruct Hx as [<-|Hx].
  - apply xor_range; [apply HP; left; reflexivity | apply HQ; left; reflexivity].
  - eapply IH; [intros y Hy; apply HP; right; exact Hy | intros y Hy; apply HQ; right; exact Hy | exact Hx].
Qed.

Lemma enc_range key nonce : forall (m : list Z), (forall x, In x m -> 0 <= x < 256) -> forall c x, In x (A.chacha20_encrypt key c nonce m) -> 0 <= x < 256.
Proof.
  intro m. remember (length m) as L eqn:HL. revert m HL.
  induction L as [L IH] using lt_wf_ind; intros m HL Hm c x Hx.
  destruct m as [|u m'].
  - rewrite enc_nil in Hx. contradiction.
  - rewrite enc_cons in Hx by discriminate. apply in_app_iff in Hx. destruct Hx as [Hx|Hx].
    + eapply xor_bytes_range; [ | apply block_range | exact Hx].
      intros y Hy. apply Hm. rewrite <- (firstn_skipn 64 (u :: m')). apply in_or_app. left. exact Hy.
    + eapply (IH (length (skipn 64 (u :: m')))); [rewrite length_skipn; cbn [length] in *; lia | reflexivity | | exact Hx].
      intros y Hy. apply Hm. rewrite <- (firstn_skipn 64 (u :: m')). apply in_or_app. right. exact Hy.
Qed.
