(** Jalon 1 : le bloc ChaCha20 de la spécification de fiat-crypto (octets [byte], mots 32 bits masqués) égale [spec/ChaCha20.v] (listes de [Z]). *)
From Stdlib Require Import ZArith List Lia.
From Stdlib Require String.
Require Import coqutil.Byte coqutil.Word.LittleEndianList coqutil.Datatypes.List.
Require Crypto.Bedrock.End2End.RupicolaCrypto.Spec.
From AizelinSB Require ChaCha20.
Import ListNotations.
Open Scope Z_scope.
Module F := Crypto.Bedrock.End2End.RupicolaCrypto.Spec.
Module A := AizelinSB.ChaCha20.

Definition bz (b : byte) : Z := byte.unsigned b.

Lemma land_ones32 x : Z.land x (Z.ones 32) = x mod 2^32.
Proof. rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma quarter_eq s : F.quarter s = A.quarter s.
Proof.
  destruct s as (((a, b), c), d).
  unfold F.quarter, A.quarter, A.add32, A.rotl32, A.M32.
  rewrite ?land_ones32. reflexivity.
Qed.

Lemma set_nth_upd (l : list Z) i v : (i < length l)%nat -> upd l i v = A.set_nth l i v.
Proof.
  intro H. unfold upd, upds, A.set_nth. cbn [length].
  destruct (length l - i)%nat eqn:E; [lia|]. cbn [firstn]. rewrite firstn_nil.
  replace (1 + i)%nat with (S i) by lia. reflexivity.
Qed.

Lemma length_set_nth (l : list Z) i v : (i < length l)%nat -> length (A.set_nth l i v) = length l.
Proof.
  intro H. unfold A.set_nth. rewrite length_app, length_app, length_firstn, length_skipn. cbn [length]. lia.
Qed.

Lemma length_upd' {E} (l : list E) i v : length (upd l i v) = length l.
Proof.
  unfold upd, upds. rewrite !length_app, !length_firstn, !length_skipn. cbn [length]. lia.
Qed.

Lemma quarterround_eq x y z t st :
  (x < length st -> y < length st -> z < length st -> t < length st ->
  F.quarterround x y z t st = A.quarterround x y z t st)%nat.
Proof.
  intros. unfold F.quarterround, A.quarterround.
  rewrite quarter_eq.
  destruct (A.quarter _) as (((a, b), c), d).
  rewrite !set_nth_upd; try reflexivity.
  all: repeat rewrite length_upd'; assumption.
Qed.

(** Octets petit-boutiste : [le_combine] (fiat, avec [Z.lor]) égale [le_to_Z] (ici, somme). *)
Lemma lor_shiftl8 x y : 0 <= x < 256 -> 0 <= y -> Z.lor x (Z.shiftl y 8) = x + 256 * y.
Proof.
  intros Hx Hy.
  assert (Hl : Z.land x (Z.shiftl y 8) = 0).
  { apply Z.bits_inj_0. intro n. rewrite Z.land_spec.
    destruct (Z.lt_ge_cases n 8) as [H | H].
    - destruct (Z.lt_ge_cases n 0) as [H0 | H0].
      + rewrite (Z.testbit_neg_r x n H0). reflexivity.
      + rewrite Z.shiftl_spec_low by lia. apply Bool.andb_false_r.
    - rewrite <- (Z.mod_small x (2^8)) by (change (2^8) with 256; lia).
      rewrite Z.mod_pow2_bits_high by lia. reflexivity. }
  pose proof (Z.add_lor_land x (Z.shiftl y 8)) as E.
  assert (Hs : Z.shiftl y 8 = y * 256) by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  rewrite Hl in E. remember (Z.shiftl y 8) as s. lia.
Qed.

Lemma le_combine_bz l : A.le_to_Z (map bz l) = le_combine l.
Proof.
  induction l as [|b l IH]; cbn [map le_combine A.le_to_Z]; [reflexivity|].
  rewrite IH. unfold bz. pose proof (byte.unsigned_range b).
  symmetry. change (le_combine (b :: l)) with (Z.lor (byte.unsigned b) (Z.shiftl (le_combine l) 8)). rewrite lor_shiftl8; try lia. pose proof (le_combine_bound l). lia.
Qed.

Lemma bz_split n x : map bz (le_split n x) = A.Z_to_le x n.
Proof.
  revert x. induction n as [|n IH]; intro x; [reflexivity|].
  cbn [A.Z_to_le]. change (le_split (S n) x) with (byte.of_Z x :: le_split n (Z.shiftr x 8)). cbn [map]. rewrite IH. f_equal.
  - unfold bz. rewrite byte.unsigned_of_Z. unfold byte.wrap. reflexivity.
  - f_equal. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma map_bz_flat (l : list Z) : map bz (flat_map (le_split 4) l) = flat_map (fun x => A.Z_to_le x 4) l.
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [flat_map]. rewrite map_app, IH, bz_split. reflexivity.
Qed.

Lemma qr_len x y z t (st : list Z) :
  (x < 16 -> y < 16 -> z < 16 -> t < 16 -> length st = 16 -> length (A.quarterround x y z t st) = 16)%nat.
Proof.
  intros. rewrite <- quarterround_eq by lia.
  unfold F.quarterround. destruct (F.quarter _) as (((a, b), c), d).
  rewrite !length_upd'. assumption.
Qed.

Lemma iter_ext {X} (P : X -> Prop) (f g : X -> X) n x :
  P x -> (forall y, P y -> P (g y) /\ f y = g y) -> Nat.iter n f x = Nat.iter n g x.
Proof.
  intros Hx H.
  assert (Hn : P (Nat.iter n g x) /\ Nat.iter n f x = Nat.iter n g x).
  { induction n as [|n IH]; [split; [exact Hx | reflexivity]|].
    destruct IH as [IH1 IH2]. rewrite !Nat.iter_succ.
    destruct (H _ IH1) as [H1 H2]. split; [exact H1|]. rewrite IH2. exact H2. }
  apply Hn.
Qed.

#[local] Hint Extern 1 (_ < _)%nat => lia : len.
#[local] Hint Resolve qr_len : len.

Lemma double_round_len st : length st = 16%nat -> length (A.double_round st) = 16%nat.
Proof.
  intro H. unfold A.double_round.
  repeat (apply qr_len; [lia|lia|lia|lia|]). assumption.
Qed.

Lemma qr_eq16 x y z t st :
  (x < 16 -> y < 16 -> z < 16 -> t < 16 -> length st = 16 ->
   F.quarterround x y z t st = A.quarterround x y z t st)%nat.
Proof. intros. apply quarterround_eq; lia. Qed.

Lemma double_round_eq st : length st = 16%nat ->
  (let ss := F.quarterround 0 4 8 12 st in
   let ss := F.quarterround 1 5 9 13 ss in
   let ss := F.quarterround 2 6 10 14 ss in
   let ss := F.quarterround 3 7 11 15 ss in
   let ss := F.quarterround 0 5 10 15 ss in
   let ss := F.quarterround 1 6 11 12 ss in
   let ss := F.quarterround 2 7 8 13 ss in
   let ss := F.quarterround 3 4 9 14 ss in ss) = A.double_round st.
Proof.
  intro H. unfold A.double_round. cbv zeta.
  rewrite (qr_eq16 0 4 8 12 st) by (eauto 30 with len).
  rewrite (qr_eq16 1 5 9 13) by (eauto 30 with len).
  rewrite (qr_eq16 2 6 10 14) by (eauto 30 with len).
  rewrite (qr_eq16 3 7 11 15) by (eauto 30 with len).
  rewrite (qr_eq16 0 5 10 15) by (eauto 30 with len).
  rewrite (qr_eq16 1 6 11 12) by (eauto 30 with len).
  rewrite (qr_eq16 2 7 8 13) by (eauto 30 with len).
  rewrite (qr_eq16 3 4 9 14) by (eauto 30 with len).
  reflexivity.
Qed.

Module Str.
  Import String. Local Open Scope string_scope.
  Definition expand_bytes : list byte := String.list_byte_of_string "expand 32-byte k".
End Str.

Lemma expand_eq : map le_combine (chunk 4 Str.expand_bytes) = [0x61707865; 0x3320646e; 0x79622d32; 0x6b206574].
Proof. vm_compute. reflexivity. Qed.

Lemma le_combine_bz4 a b c d : A.le_to_Z [bz a; bz b; bz c; bz d] = le_combine [a; b; c; d].
Proof. exact (le_combine_bz [a; b; c; d]). Qed.

Lemma init_eq e key nonce ctr :
  map le_combine (chunk 4 e) = [0x61707865; 0x3320646e; 0x79622d32; 0x6b206574] ->
  length key = 32%nat -> length nonce = 12%nat -> 0 <= ctr < 2^32 ->
  (map le_combine (chunk 4 e) ++ map le_combine (chunk 4 key)
    ++ map le_combine (chunk 4 (le_split 4 ctr ++ nonce)))%list
  = A.chacha_init (map bz key) ctr (map bz nonce).
Proof.
  intros He Hk Hn Hc.
  rewrite chunk_app_chunk by first [apply length_le_split | discriminate].
  do 32 (destruct key as [|?k key]; [cbn in Hk; discriminate|]). destruct key; [|cbn in Hk; discriminate].
  do 12 (destruct nonce as [|?n nonce]; [cbn in Hn; discriminate|]). destruct nonce; [|cbn in Hn; discriminate].
  rewrite He. unfold A.chacha_init, A.sigma, A.chunk, chunk.
  cbn -[le_combine le_split A.le_to_Z bz].
  rewrite ?le_combine_bz4.
  rewrite le_combine_split. rewrite (Z.mod_small ctr) by (cbn; lia). reflexivity.
Qed.

Lemma init_len key nonce ctr :
  length key = 32%nat -> length nonce = 12%nat ->
  length (A.chacha_init (map bz key) ctr (map bz nonce)) = 16%nat.
Proof.
  intros Hk Hn.
  do 32 (destruct key as [|?k key]; [cbn in Hk; discriminate|]). destruct key; [|cbn in Hk; discriminate].
  do 12 (destruct nonce as [|?n nonce]; [cbn in Hn; discriminate|]). destruct nonce; [|cbn in Hn; discriminate].
  unfold A.chacha_init, A.sigma, A.chunk. cbn. reflexivity.
Qed.

Theorem chacha20_block_bridge key nonce ctr :
  length key = 32%nat -> length nonce = 12%nat -> 0 <= ctr < 2^32 ->
  map bz (F.chacha20_block key (le_split 4 ctr ++ nonce))
  = A.chacha20_block (map bz key) ctr (map bz nonce).
Proof.
  intros Hk Hn Hc.
  unfold F.chacha20_block, A.chacha20_block. cbv zeta.
  rewrite init_eq by first [assumption | vm_compute; reflexivity].
  pose proof (init_len key nonce ctr Hk Hn) as Hlen.
  set (st := A.chacha_init (map bz key) ctr (map bz nonce)) in *.
  rewrite map_bz_flat.
  rewrite (iter_ext (fun l => length l = 16%nat) _ A.double_round 10 st Hlen).
  2:{ intros y Hy. split; [apply double_round_len; exact Hy | exact (double_round_eq y Hy)]. }
  f_equal. apply map_ext. intros (s, t). unfold A.add32. rewrite land_ones32. reflexivity.
Qed.

Print Assumptions chacha20_block_bridge.
