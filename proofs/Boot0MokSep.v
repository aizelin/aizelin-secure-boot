(** Jalon 6a (iii), MOK de [s_call], étapes (2) et (3) : [parr] = octets ; échange du contenu d'un tableau d'octets
    (même longueur) dans une mémoire séparée ; mise à jour qui préserve la séparation. *)
From Stdlib Require Import ZArith Lia List Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array bedrock2.ArrayCasts bedrock2.FE310CSemantics.
From AizelinSB Require Import Ed25519 Sha512Mem.
From AizelinSBProofs Require Import Ed25519ScCheck.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation u := Zmod.unsigned.
Local Notation word := (bits 32).
Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).
Local Notation bytes p bs := (array ptsto (bits.of_Z 32 1) p bs).

Section Sep.
Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.

Lemma scalar32_bytes (q w : word) :
  Lift1Prop.iff1 (scalar32 q w) (bytes q (le_split 4 (u w))).
Proof.
  cbv [scalar32 truncated_word]. rewrite bytes_of_truncated_scalar.
  change (Memory.bytes_per access_size.four) with 4%nat. reflexivity.
Qed.

(** (2) *)
Lemma parr_bytes (a : word) (ks : list (word * word)) :
  Lift1Prop.iff1 (parr a ks) (bytes a (lbs (flat_map (fun p => [fst p; snd p]) ks))).
Proof.
  revert a. induction ks as [|[x y] ks IH]; intros a.
  - reflexivity.
  - cbv [parr] in *. cbn [array flat_map fst snd]. cbv [pairw]. cbn [fst snd].
    set (l := flat_map (fun p => [fst p; snd p]) ks) in *.
    change (lbs (x :: y :: l)) with (le_split 4 (u x) ++ (le_split 4 (u y) ++ lbs l)).
    pose proof (length_le_split 4 (u x)) as Lx. pose proof (length_le_split 4 (u y)) as Ly.
    rewrite (IH (a .+ 8)).
    rewrite <- (merge_step a (le_split 4 (u x)) (le_split 4 (u y) ++ lbs l) 4) by (try rewrite Lx; lia).
    rewrite <- (merge_step (a .+ 4) (le_split 4 (u y)) (lbs l) 4) by (try rewrite Ly; lia).
    replace ((a .+ 4) .+ 4) with (a .+ 8) by (rewrite <- Zmod.add_assoc; f_equal; rewrite <- Zmod.of_Z_add; reflexivity).
    rewrite !scalar32_bytes.
    etransitivity; [apply sep_assoc|]. reflexivity.
Qed.

(** (3) *)
Lemma split_upd (m mR mH u : mem) :
  map.split m mR mH -> (forall k, map.get u k <> None -> map.get mH k <> None) ->
  map.split (map.putmany m u) mR (map.putmany mH u).
Proof.
  intros [Hm Hd] Hk. split.
  - subst m. symmetry. apply map.putmany_assoc.
  - apply map.disjoint_putmany_r. split; [exact Hd|].
    intros k v1 v2 G1 G2. specialize (Hk k). destruct (map.get mH k) eqn:E.
    + exact (Hd k v1 b G1 E).
    + apply Hk; [congruence|reflexivity].
Qed.

Lemma bytes_swap (p : word) (B B' : list byte) (R : mem -> Prop) (mH : mem) :
  (bytes p B * R)%sep mH -> List.length B' = List.length B -> (Z.of_nat (List.length B) <= 2 ^ 32)%Z ->
  (bytes p B' * R)%sep (map.putmany mH (map.of_list_word_at p B')).
Proof.
  intros H Hl Hb.
  assert (Hb2 : (Z.of_nat (List.length B') <= 2 ^ 32)%Z) by (rewrite Hl; exact Hb).
  destruct H as (mB & mR & Hs & HB & HR).
  apply (@array1_iff_eq_of_list_word_at 32 _ byte mem mem_ok p B Hb) in HB.
  cbv [sepclause_of_map] in HB. subst mB.
  set (N := map.of_list_word_at p B') in *.
  set (M := map.of_list_word_at p B) in *.
  assert (Hdom : forall k, map.get N k <> None <-> map.get M k <> None).
  { intros k. subst N M. rewrite !(map.get_of_list_word_at_domain (width:=32) ltac:(lia)). rewrite Hl. tauto. }
  apply map.split_comm in Hs.
  pose proof (split_upd _ _ _ N Hs (fun k Hk => proj1 (Hdom k) Hk)) as Hs2.
  assert (HMN : map.putmany M N = N).
  { apply map.map_ext. intros k. rewrite map.get_putmany_dec. destruct (map.get N k) eqn:E; [reflexivity|].
    destruct (map.get M k) eqn:E2; [|reflexivity]. exfalso. apply (proj2 (Hdom k)); congruence. }
  rewrite HMN in Hs2. apply map.split_comm in Hs2.
  exists N, mR. split; [exact Hs2|]. split; [|exact HR].
  apply (@array1_iff_eq_of_list_word_at 32 _ byte mem mem_ok p B' Hb2). reflexivity.
Qed.

Print Assumptions parr_bytes.
Print Assumptions bytes_swap.
Print Assumptions split_upd.
End Sep.
