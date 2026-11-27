(** Remplissage et repliement sur les blocs de [spec/Sha512.v] : formes utilisées par la preuve de [sha512]. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
From AizelinSB Require Import Sha512 Sha512Spec.
Open Scope Z_scope.

Fixpoint foldc (h bs : list Z) (n : nat) : list Z :=
  match n with O => h | S k => foldc (Sha512.compress h (firstn 128 bs)) (skipn 128 bs) k end.

Lemma blocks_fold_foldc fuel : forall (bs h : list Z) n,
  List.length bs = (128 * n)%nat -> (n <= fuel)%nat -> blocks_fold h bs fuel = foldc h bs n.
Proof.
  induction fuel; intros bs h n Hl Hf.
  - assert (n = 0)%nat by lia. subst. destruct bs; [reflexivity|simpl in Hl; lia].
  - destruct n as [|n].
    + destruct bs; [reflexivity|simpl in Hl; lia].
    + destruct bs as [|b r]; [simpl in Hl; lia|].
      cbn [blocks_fold foldc]. rewrite take_firstn, drop_skipn.
      apply IHfuel; [rewrite length_skipn; cbn [List.length] in *; lia|lia].
Qed.

Lemma foldc_app n : forall (h A B : list Z) m,
  List.length A = (128 * n)%nat -> foldc h (A ++ B) (n + m) = foldc (foldc h A n) B m.
Proof.
  induction n; intros h A B m HA.
  - destruct A; [reflexivity|simpl in HA; lia].
  - cbn [Nat.add foldc]. 
    assert (E1: firstn 128 (A ++ B) = firstn 128 A) by (rewrite firstn_app; replace (128 - List.length A)%nat with 0%nat by lia; cbn; rewrite app_nil_r; reflexivity).
    assert (E2: skipn 128 (A ++ B) = skipn 128 A ++ B) by (rewrite skipn_app; replace (128 - List.length A)%nat with 0%nat by lia; reflexivity).
    rewrite E1, E2. apply IHn. rewrite length_skipn. lia.
Qed.

Lemma foldc_prefix (h bs : list Z) n : (128 * n <= List.length bs)%nat ->
  foldc h bs n = foldc h (firstn (128 * n) bs) n.
Proof.
  intros H.
  pose proof (foldc_app n h (firstn (128 * n) bs) (skipn (128 * n) bs) 0 ltac:(rewrite length_firstn; lia)) as E.
  rewrite Nat.add_0_r, firstn_skipn in E. cbn [foldc] in E. exact E.
Qed.

Lemma foldc_step (h bs : list Z) n : (128 * (S n) <= List.length bs)%nat ->
  foldc h bs (S n) = Sha512.compress (foldc h bs n) (firstn 128 (skipn (128 * n) bs)).
Proof.
  intros H.
  pose proof (foldc_app n h (firstn (128 * n) bs) (skipn (128 * n) bs) 1 ltac:(rewrite length_firstn; lia)) as E.
  rewrite firstn_skipn in E. rewrite Nat.add_1_r in E. rewrite E. cbn [foldc].
  rewrite <-(foldc_prefix h bs n) by lia. reflexivity.
Qed.

(** be_bytes : concaténation et mots de 32 bits. *)
Lemma be_bytes_add a b : forall n, be_bytes n (a + b) = be_bytes (n / 256 ^ Z.of_nat b) a ++ be_bytes n b.
Proof.
  induction b; intros n.
  - rewrite Nat.add_0_r. simpl. rewrite Z.div_1_r, app_nil_r. reflexivity.
  - rewrite Nat.add_succ_r. cbn [be_bytes]. rewrite IHb.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite Z.div_div by (try apply Z.pow_nonneg; try apply Z.pow_pos_nonneg; lia).
    rewrite <-List.app_assoc. rewrite (Z.mul_comm 256). reflexivity.
Qed.

Lemma repeat_z_length x n : List.length (repeat_z x n) = n.
Proof. induction n; simpl; auto. Qed.

Lemma be_bytes_length n m : List.length (be_bytes n m) = m.
Proof. revert n; induction m; intros; simpl; [reflexivity|]. rewrite length_app, IHm. simpl. lia. Qed.

Definition nfull (msg : list Z) : nat := (List.length msg / 128)%nat.
Definition nblk (msg : list Z) : nat := if (111 <? List.length msg mod 128)%nat then 2%nat else 1%nat.
Definition zeros (msg : list Z) : nat := Z.to_nat ((111 - Z.of_nat (List.length msg)) mod 128).
Definition Tail (msg : list Z) : list Z :=
  skipn (128 * nfull msg) msg ++ [128] ++ repeat_z 0 (zeros msg) ++ be_bytes (8 * Z.of_nat (List.length msg)) 16.

Lemma pad_split msg : pad msg = firstn (128 * nfull msg) msg ++ Tail msg.
Proof.
  unfold pad, Tail, zeros. rewrite <-(firstn_skipn (128 * nfull msg) msg) at 1.
  rewrite <-!List.app_assoc. reflexivity.
Qed.

Lemma zeros_val msg : Z.of_nat (zeros msg) = if (111 <? List.length msg mod 128)%nat then 239 - Z.of_nat (List.length msg mod 128) else 111 - Z.of_nat (List.length msg mod 128).
Proof.
  unfold zeros. set (l := List.length msg).
  assert (Hl: Z.of_nat l = 128 * Z.of_nat (l / 128) + Z.of_nat (l mod 128)).
  { pose proof (Nat.div_mod l 128 ltac:(lia)). lia. }
  assert (Hr: (l mod 128 < 128)%nat) by (apply Nat.mod_upper_bound; lia).
  set (r := (l mod 128)%nat) in *. set (q := (l / 128)%nat) in *.
  replace (111 - Z.of_nat l) with ((111 - Z.of_nat r) + (-Z.of_nat q) * 128) by lia.
  rewrite Z.mod_add by lia.
  destruct (Nat.ltb_spec 111 r) as [H|H].
  - replace (111 - Z.of_nat r) with ((239 - Z.of_nat r) + (-1) * 128) by lia. rewrite Z.mod_add by lia.
    rewrite Z.mod_small by lia. rewrite Z2Nat.id by lia. reflexivity.
  - rewrite Z.mod_small by lia. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma Tail_length msg : List.length (Tail msg) = (128 * nblk msg)%nat.
Proof.
  unfold Tail. rewrite !length_app, length_skipn, repeat_z_length, be_bytes_length. cbn [List.length].
  pose proof (zeros_val msg) as Hz. unfold nblk, nfull.
  set (l := List.length msg) in *.
  assert (Hl: l = (128 * (l / 128) + l mod 128)%nat) by (apply Nat.div_mod; lia).
  assert (Hr: (l mod 128 < 128)%nat) by (apply Nat.mod_upper_bound; lia).
  destruct (Nat.ltb_spec 111 (l mod 128)); lia.
Qed.

Lemma sha_decomp msg :
  Sha512.sha512 msg = flat_map (fun w => be_bytes w 8) (foldc (foldc H0 msg (nfull msg)) (Tail msg) (nblk msg)).
Proof.
  unfold Sha512.sha512. 
  assert (HP: List.length (pad msg) = (128 * (nfull msg + nblk msg))%nat).
  { rewrite pad_split, length_app, length_firstn, Tail_length. unfold nfull.
    pose proof (Nat.div_mod (List.length msg) 128 ltac:(lia)). rewrite Nat.min_l by lia. lia. }
  rewrite (blocks_fold_foldc (List.length (pad msg)) (pad msg) H0 (nfull msg + nblk msg)) by lia.
  rewrite pad_split. rewrite foldc_app by (rewrite length_firstn; unfold nfull; pose proof (Nat.div_mod (List.length msg) 128 ltac:(lia)); lia).
  rewrite <-(foldc_prefix H0 msg (nfull msg)) by (unfold nfull; pose proof (Nat.div_mod (List.length msg) 128 ltac:(lia)); lia).
  reflexivity.
Qed.

Lemma be_bytes_shift m : forall n c, be_bytes (n + c * 256 ^ Z.of_nat m) m = be_bytes n m.
Proof.
  induction m; intros n c; [reflexivity|].
  cbn [be_bytes]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  assert (E: n + c * (256 * 256 ^ Z.of_nat m) = n + (c * 256 ^ Z.of_nat m) * 256) by ring.
  rewrite E. rewrite Z.div_add by lia. rewrite Z.mod_add by lia.
  rewrite IHm. reflexivity.
Qed.

Lemma be_bytes_pair h l : 0 <= h -> 0 <= l < 2^32 -> be_bytes (h * 2^32 + l) 8 = be_bytes h 4 ++ be_bytes l 4.
Proof.
  intros Hh Hl. replace 8%nat with (4 + 4)%nat by reflexivity. rewrite be_bytes_add.
  replace (Z.of_nat 4) with 4 by reflexivity.
  assert (E1: (h * 2^32 + l) / 256 ^ 4 = h) by (replace (256 ^ 4) with (2^32) by reflexivity; rewrite Z.div_add_l by lia; rewrite (Z.div_small l) by lia; lia).
  rewrite E1. f_equal.
  replace (h * 2^32 + l) with (l + h * 256 ^ Z.of_nat 4) by (change (Z.of_nat 4) with 4; ring).
  apply be_bytes_shift.
Qed.

Lemma repeat_z_snoc m : repeat_z 0 m ++ [0] = 0 :: repeat_z 0 m.
Proof. induction m; simpl; [reflexivity|]. rewrite IHm. reflexivity. Qed.

Lemma be_bytes_zero m : be_bytes 0 m = repeat_z 0 m.
Proof. induction m; simpl; [reflexivity|]. rewrite Z.div_0_l by lia. rewrite IHm. apply repeat_z_snoc. Qed.

Lemma len_bytes (N : Z) : 0 <= N < 2^35 ->
  be_bytes N 16 = repeat_z 0 8 ++ (be_bytes (N / 2^32) 4 ++ be_bytes (N mod 2^32) 4).
Proof.
  intros H. replace 16%nat with (8 + 8)%nat by reflexivity. rewrite be_bytes_add.
  replace (Z.of_nat 8) with 8 by reflexivity.
  assert (E: N / 256 ^ 8 = 0) by (apply Z.div_small; split; [lia|]; replace (256 ^ 8) with (2^64) by reflexivity; lia).
  rewrite E, be_bytes_zero.
  f_equal. rewrite (Z.div_mod N (2^32)) at 1 by lia. rewrite Z.mul_comm.
  rewrite be_bytes_pair; [reflexivity|apply Z.div_pos; lia|apply Z.mod_pos_bound; lia].
Qed.

Lemma Tail_nth msg i : (i < List.length (Tail msg))%nat ->
  nth i (Tail msg) 0 =
  if (i <? List.length msg mod 128)%nat then nth (128 * nfull msg + i) msg 0
  else if (i =? List.length msg mod 128)%nat then 128
  else if (i <? List.length msg mod 128 + 1 + zeros msg)%nat then 0
  else nth (i - (List.length msg mod 128 + 1 + zeros msg)) (be_bytes (8 * Z.of_nat (List.length msg)) 16) 0.
Proof.
  intros Hi. unfold Tail.
  assert (HA: List.length (skipn (128 * nfull msg) msg) = (List.length msg mod 128)%nat).
  { rewrite length_skipn. unfold nfull. pose proof (Nat.div_mod (List.length msg) 128 ltac:(lia)). lia. }
  set (r := (List.length msg mod 128)%nat) in *.
  destruct (Nat.ltb_spec i r).
  - rewrite app_nth1 by lia. rewrite nth_skipn. reflexivity.
  - rewrite app_nth2 by lia. rewrite HA. destruct (Nat.eqb_spec i r).
    + subst i. replace (r - r)%nat with 0%nat by lia. reflexivity.
    + replace (i - r)%nat with (S (i - r - 1)) by lia. cbn [app nth].
      destruct (Nat.ltb_spec i (r + 1 + zeros msg)).
      * rewrite app_nth1 by (rewrite repeat_z_length; lia).
        assert (Hr: forall n k, (k < n)%nat -> nth k (repeat_z 0 n) 0 = 0).
        { intros q; induction q; intros k Hk; [lia|]. simpl. destruct k; [reflexivity|apply IHq; lia]. }
        apply Hr. lia.
      * rewrite app_nth2 by (rewrite repeat_z_length; lia). rewrite repeat_z_length.
        f_equal. lia.
Qed.

Lemma nfull_le (l : list Z) : (128 * nfull l <= List.length l)%nat.
Proof. unfold nfull. pose proof (Nat.div_mod (List.length l) 128 ltac:(lia)). lia. Qed.

(** Partie « octets du message, 0x80, zéros » du bloc final, et mot de 64 bits de la longueur en bits. *)
Definition Pre (msg : list Z) : list Z := skipn (128 * nfull msg) msg ++ [128] ++ repeat_z 0 (zeros msg).
Definition LenHi (msg : list Z) : Z := (8 * Z.of_nat (List.length msg)) / 2 ^ 32.
Definition LenLo (msg : list Z) : Z := (8 * Z.of_nat (List.length msg)) mod 2 ^ 32.

Lemma Pre_length msg : List.length (Pre msg) = (128 * nblk msg - 16)%nat.
Proof.
  unfold Pre. rewrite !length_app, length_skipn, repeat_z_length. cbn [List.length].
  pose proof (zeros_val msg) as Hz. unfold nblk, nfull.
  set (l := List.length msg) in *.
  pose proof (Nat.div_mod l 128 ltac:(lia)). pose proof (Nat.mod_upper_bound l 128 ltac:(lia)).
  destruct (Nat.ltb_spec 111 (l mod 128)); lia.
Qed.

Lemma Tail_alt msg : Z.of_nat (List.length msg) < 2 ^ 32 ->
  Tail msg = Pre msg ++ (repeat_z 0 8 ++ (be_bytes (LenHi msg) 4 ++ be_bytes (LenLo msg) 4)).
Proof.
  intros H. unfold Tail, Pre, LenHi, LenLo. rewrite len_bytes by (split; [lia|]; replace (2^35) with (8 * 2^32) by reflexivity; lia).
  rewrite <-!List.app_assoc. reflexivity.
Qed.

Lemma nth_repeat0 n k : nth k (repeat_z 0 n) 0 = 0.
Proof. revert k; induction n; intros k; simpl; [destruct k; reflexivity|]. destruct k; [reflexivity|apply IHn]. Qed.

Lemma app_nth_rep (A : list Z) (n i : nat) : nth i (A ++ repeat_z 0 n) 0 = if (i <? List.length A)%nat then nth i A 0 else 0.
Proof.
  destruct (Nat.ltb_spec i (List.length A)).
  - apply app_nth1. lia.
  - rewrite app_nth2 by lia. apply nth_repeat0.
Qed.

(** Octets du bloc final : avant les 8 derniers, ceux de [Pre] suivis de zéros ; les 8 derniers, la longueur. *)
Lemma Tail_low msg i : Z.of_nat (List.length msg) < 2 ^ 32 -> (i < 128 * nblk msg - 8)%nat ->
  nth i (Tail msg) 0 = if (i <? List.length (Pre msg))%nat then nth i (Pre msg) 0 else 0.
Proof.
  intros H Hi. rewrite Tail_alt by assumption. pose proof (Pre_length msg) as HP.
  destruct (Nat.ltb_spec i (List.length (Pre msg))).
  - apply app_nth1. lia.
  - rewrite app_nth2 by lia. rewrite app_nth1 by (rewrite repeat_z_length; simpl; lia). apply nth_repeat0.
Qed.

Lemma Tail_high msg k : Z.of_nat (List.length msg) < 2 ^ 32 -> (k < 8)%nat ->
  nth (128 * nblk msg - 8 + k) (Tail msg) 0 = nth k (be_bytes (LenHi msg) 4 ++ be_bytes (LenLo msg) 4) 0.
Proof.
  intros H Hk. rewrite Tail_alt by assumption. pose proof (Pre_length msg) as HP.
  assert (Hn: (16 <= 128 * nblk msg)%nat) by (unfold nblk; destruct (_ <? _)%nat; lia).
  rewrite app_nth2 by lia. rewrite app_nth2 by (rewrite repeat_z_length; lia). rewrite repeat_z_length.
  f_equal. lia.
Qed.

Lemma nblk_bounds (l : list Z) : (1 <= nblk l <= 2)%nat.
Proof. unfold nblk. destruct (_ <? _)%nat; lia. Qed.

Lemma Tail_len_Z msg : List.length (Tail msg) = (128 * nblk msg)%nat.
Proof. apply Tail_length. Qed.
