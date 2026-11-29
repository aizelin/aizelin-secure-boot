(** Accès à un octet d'un tableau d'octets en mémoire bedrock2 (32 bits) : chargement et rangement à l'indice [i]. *)
From Stdlib Require Import ZArith List Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import bedrock2.Semantics bedrock2.Memory bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require Import Rupicola.Lib.Api.
Import ListNotations.
Local Open Scope Z_scope.

Definition setnth {A : Type} (i : nat) (x : A) (l : list A) : list A := firstn i l ++ x :: skipn (S i) l.

Lemma length_setnth {A} i (x : A) l : (i < length l)%nat -> length (setnth i x l) = length l.
Proof. intro H. unfold setnth. rewrite length_app. cbn [length]. rewrite length_firstn, length_skipn. lia. Qed.

Lemma hd_skipn_nth {A} (d : A) i l : hd d (skipn i l) = nth i l d.
Proof. revert l; induction i; intros [|x l]; cbn; auto. Qed.

Lemma firstn_setnth {A} n (x : A) xs : (n < length xs)%nat -> firstn n (setnth n x xs) = firstn n xs.
Proof.
  intro H. unfold setnth. rewrite firstn_app, length_firstn.
  replace (n - Nat.min n (length xs))%nat with 0%nat by lia. cbn [firstn]. rewrite app_nil_r.
  rewrite firstn_firstn. rewrite Nat.min_id. reflexivity.
Qed.

Lemma skipn_setnth {A} n (x : A) xs : (n < length xs)%nat -> skipn n (setnth n x xs) = x :: skipn (S n) xs.
Proof.
  intro H. unfold setnth. rewrite skipn_app, length_firstn.
  replace (n - Nat.min n (length xs))%nat with 0%nat by lia.
  rewrite skipn_all2 by (rewrite length_firstn; lia). cbn [app]. reflexivity.
Qed.

Lemma skipn_S_setnth {A} n (x : A) xs : (n < length xs)%nat -> skipn (S n) (setnth n x xs) = skipn (S n) xs.
Proof.
  intro H. unfold setnth. rewrite skipn_app, length_firstn.
  rewrite skipn_all2 by (rewrite length_firstn; lia).
  replace (S n - Nat.min n (length xs))%nat with 1%nat by lia. cbn [app skipn]. reflexivity.
Qed.

Section Arr.
  Context {mem : map.map (bits 32) byte} {mem_ok : map.ok mem}.
  Local Notation word := (bits 32).
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).

  Lemma arr_load (xs : list byte) (p i : word) R (m : mem) :
    (arr p xs * R)%sep m -> Zmod.unsigned i < Z.of_nat (length xs) ->
    Memory.load access_size.one m (Zmod.add p i)
    = Some (bits.of_Z 32 (byte.unsigned (nth (Z.to_nat (Zmod.unsigned i)) xs Byte.x00))).
  Proof.
    intros Hm Hi.
    pose proof (bytearray_index_inbounds (mem := mem) xs p i Hi) as E; cbv zeta in E; seprewrite_in E Hm.
    rewrite <- hd_skipn_nth with (d := Byte.x00).
    assert (Hd : hd (byte.of_Z 0) (skipn (Z.to_nat (Zmod.unsigned i)) xs) = hd Byte.x00 (skipn (Z.to_nat (Zmod.unsigned i)) xs)).
    { destruct (skipn _ xs); reflexivity. }
    rewrite <- Hd.
    eapply load_one_of_sep. ecancel_assumption.
  Qed.

  Lemma arr_store (xs : list byte) (p i v : word) R (m : mem) (post : mem -> Prop) :
    (arr p xs * R)%sep m -> Zmod.unsigned i < Z.of_nat (length xs) ->
    (forall m', (arr p (setnth (Z.to_nat (Zmod.unsigned i)) (byte.of_Z (Zmod.unsigned v)) xs) * R)%sep m' -> post m') ->
    exists m1, Memory.store access_size.one m (Zmod.add p i) v = Some m1 /\ post m1.
  Proof.
    intros Hm Hi Hpost.
    pose proof (bytearray_index_inbounds (mem := mem) xs p i Hi) as E; cbv zeta in E; seprewrite_in E Hm.
    eapply store_one_of_sep; [ecancel_assumption|].
    intros m' Hm'. apply Hpost.
    pose proof (Zmod.unsigned_range i) as Hr.
    assert (Hn : (Z.to_nat (Zmod.unsigned i) < length xs)%nat) by lia.
    set (n := Z.to_nat (Zmod.unsigned i)) in *.
    set (x := byte.of_Z (Zmod.unsigned v)) in *.
    assert (Hi' : Zmod.unsigned i < Z.of_nat (length (setnth n x xs))) by (rewrite length_setnth by lia; exact Hi).
    pose proof (bytearray_index_inbounds (mem := mem) (setnth n x xs) p i Hi') as E2; cbv zeta in E2.
    fold n in E2. seprewrite E2.
    rewrite firstn_setnth, skipn_setnth, skipn_S_setnth by lia. cbn [hd].
    ecancel_assumption.
  Qed.
End Arr.

Lemma firstn_S_nth {A} (d : A) j (l : list A) : (j < length l)%nat -> firstn (S j) l = firstn j l ++ [nth j l d].
Proof.
  revert l; induction j as [|j IH]; intros [|x l] H; cbn in H; try lia.
  - reflexivity.
  - cbn [firstn nth app]. f_equal. apply IH. lia.
Qed.

(** Copie octet par octet : mettre [blk[j]] à la position [j] de [firstn j blk ++ zéros]. *)
Lemma setnth_copy (blk : list byte) j :
  (j < length blk)%nat -> (length blk <= 16)%nat ->
  setnth j (nth j blk Byte.x00) (firstn j blk ++ repeat Byte.x00 (17 - j))
  = firstn (S j) blk ++ repeat Byte.x00 (17 - S j).
Proof.
  intros H1 H2. unfold setnth.
  assert (Hl : length (firstn j blk) = j) by (rewrite length_firstn; lia).
  rewrite firstn_app, Hl, Nat.sub_diag, firstn_O, app_nil_r, firstn_firstn, Nat.min_id.
  rewrite skipn_app, Hl. rewrite skipn_all2 by lia.
  replace (S j - j)%nat with 1%nat by lia.
  replace (17 - j)%nat with (S (16 - j)) by lia. cbn [repeat skipn app].
  rewrite (firstn_S_nth Byte.x00 j blk H1). rewrite <- app_assoc. cbn [app].
  replace (17 - S j)%nat with (16 - j)%nat by lia. reflexivity.
Qed.

Section ArrMap.
  Context {mem : map.map (bits 32) byte} {mem_ok : map.ok mem}.
  Lemma arr_to_wordmap (p : bits 32) (bs : list byte) R (m : mem) :
    (array ptsto (bits.of_Z 32 1) p bs * R)%sep m -> Z.of_nat (length bs) <= 2 ^ 32 ->
    (Separation.sepclause_of_map (map.of_list_word_at p bs) * R)%sep m.
  Proof.
    intros H Hl. pose proof (array1_iff_eq_of_list_word_at (map := mem) p bs Hl) as E. seprewrite_in E H. exact H.
  Qed.
End ArrMap.

Section ArrSplit.
  Context {mem : map.map (bits 32) byte} {mem_ok : map.ok mem}.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).

  Lemma arr_split2 (p : bits 32) (l : list byte) k :
    (k <= length l)%nat ->
    Lift1Prop.iff1 (arr p l) (arr p (firstn k l) * arr (Zmod.add p (bits.of_Z 32 (Z.of_nat k))) (skipn k l))%sep.
  Proof.
    intro H. pose proof (bytearray_append (mem := mem) (firstn k l) (skipn k l) p) as E.
    rewrite firstn_skipn, length_firstn, Nat.min_l in E by lia. exact E.
  Qed.

  (** Un tableau se découpe en trois morceaux : préfixe de [k] octets, bloc de [n] octets, suffixe. *)
  Lemma arr_split3 (p : bits 32) (l : list byte) k n :
    (k + n <= length l)%nat ->
    Lift1Prop.iff1 (arr p l)
      (arr p (firstn k l) * (arr (Zmod.add p (bits.of_Z 32 (Z.of_nat k))) (firstn n (skipn k l))
        * arr (Zmod.add p (bits.of_Z 32 (Z.of_nat (k + n)))) (skipn (k + n) l)))%sep.
  Proof.
    intro H.
    etransitivity; [apply arr_split2 with (k := k); lia|].
    apply Proper_sep_iff1; [reflexivity|].
    etransitivity; [apply arr_split2 with (k := n); rewrite length_skipn; lia|].
    apply Proper_sep_iff1; [reflexivity|].
    rewrite skipn_skipn. replace (n + k)%nat with (k + n)%nat by lia.
    replace (Zmod.add (Zmod.add p (bits.of_Z 32 (Z.of_nat k))) (bits.of_Z 32 (Z.of_nat n)))
      with (Zmod.add p (bits.of_Z 32 (Z.of_nat (k + n)))).
    - reflexivity.
    - rewrite Nat2Z.inj_add. rewrite (Zmod.of_Z_add (Z.of_nat k) (Z.of_nat n)).
      rewrite <- Zmod.add_assoc. reflexivity.
  Qed.

  Lemma skipn_len_app {A} (a b : list A) n : length a = n -> skipn n (a ++ b) = b.
  Proof. intro H. subst n. induction a; cbn; auto. Qed.
  Lemma firstn_len_app {A} (a b : list A) n : length a = n -> firstn n (a ++ b) = a.
  Proof. intro H. subst n. induction a; cbn; [reflexivity|]. f_equal. exact IHa. Qed.

  (** Remplacer une fenêtre de [n] octets d'un tableau. *)
  Lemma arr_window (p : bits 32) (L W : list byte) k n :
    (k + n <= length L)%nat -> length W = n ->
    Lift1Prop.iff1 (arr p (firstn k L ++ W ++ skipn (k + n) L))
      (arr p (firstn k L) * (arr (Zmod.add p (bits.of_Z 32 (Z.of_nat k))) W
        * arr (Zmod.add p (bits.of_Z 32 (Z.of_nat (k + n)))) (skipn (k + n) L)))%sep.
  Proof.
    intros H HW.
    assert (Hl1 : length (firstn k L) = k) by (rewrite length_firstn; lia).
    assert (Hl : length (firstn k L ++ W ++ skipn (k + n) L) = length L) by (rewrite !length_app, Hl1, HW, length_skipn; lia).
    etransitivity; [apply arr_split3 with (k := k) (n := n); lia|].
    set (L' := firstn k L ++ W ++ skipn (k + n) L).
    assert (E1 : firstn k L' = firstn k L) by (subst L'; apply firstn_len_app; exact Hl1).
    assert (E2 : skipn k L' = W ++ skipn (k + n) L) by (subst L'; apply skipn_len_app; exact Hl1).
    assert (E3 : firstn n (skipn k L') = W) by (rewrite E2; apply firstn_len_app; exact HW).
    assert (E4 : skipn (k + n) L' = skipn (k + n) L).
    { replace (k + n)%nat with (n + k)%nat by lia. rewrite <- skipn_skipn, E2. replace (n + k)%nat with (k + n)%nat by lia.
      rewrite skipn_len_app by exact HW. reflexivity. }
    rewrite E1, E3, E4. reflexivity.
  Qed.
End ArrSplit.

Section ArrStoreK.
  Context {mem : map.map (bits 32) byte} {mem_ok : map.ok mem}.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).
  (** Variante à indice littéral : [Zmod.unsigned i = Z.of_nat k]. *)
  Lemma arr_store_k (xs : list byte) (p i v : bits 32) R (m : mem) (post : mem -> Prop) k :
    (arr p xs * R)%sep m -> Zmod.unsigned i = Z.of_nat k -> (k < length xs)%nat ->
    (forall m', (arr p (setnth k (byte.of_Z (Zmod.unsigned v)) xs) * R)%sep m' -> post m') ->
    exists m1, Memory.store access_size.one m (Zmod.add p i) v = Some m1 /\ post m1.
  Proof.
    intros Hm Hi Hk Hpost. eapply arr_store; [exact Hm | lia | ].
    intros m' Hm'. apply Hpost. rewrite Hi, Nat2Z.id in Hm'. exact Hm'.
  Qed.
End ArrStoreK.

Lemma nth_firstn_lt {A} (d : A) n j (l : list A) : (j < n)%nat -> nth j (firstn n l) d = nth j l d.
Proof.
  revert j l; induction n as [|n IH]; intros j l H; [lia|].
  destruct l as [|x l]; [destruct j; reflexivity|].
  destruct j as [|j]; [reflexivity|]. cbn [firstn nth]. apply IH. lia.
Qed.
