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
