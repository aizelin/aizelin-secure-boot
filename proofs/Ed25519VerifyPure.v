(** Jalon 5.3 : partie pure de [ed25519_verify] : longueur du condensat SHA-512, octets ↔ entiers, et la combinaison des
    résultats partiels ([verify_core]) contre [Ed25519.verify]. *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Byte coqutil.Word.LittleEndianList coqutil.Word.Bitwidth32.
From AizelinSB Require Import Sha512 Ed25519.
From AizelinSBProofs Require Import Ed25519ScCheck.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation u := Zmod.unsigned.
Local Notation mz := (List.map byte.unsigned).

(** SHA-512 rend 64 octets. *)
Lemma length_be_bytes n len : List.length (be_bytes n len) = len.
Proof.
  revert n; induction len as [|m IH]; intro n; cbn [be_bytes]; [reflexivity|].
  rewrite length_app, IH. cbn. lia.
Qed.

Lemma length_compress h b : List.length h = 8%nat -> List.length (compress h b) = 8%nat.
Proof.
  intros H. unfold compress. rewrite length_map, length_combine, H.
  destruct (rounds (of_list h) K (schedule (words b 16) 64)) as [[[[[[[a1 a2] a3] a4] a5] a6] a7] a8]. reflexivity.
Qed.

Lemma length_blocks_fold fuel : forall h bs, List.length h = 8%nat -> List.length (blocks_fold h bs fuel) = 8%nat.
Proof.
  induction fuel as [|f IH]; intros h bs H; cbn [blocks_fold]; [exact H|].
  destruct bs; [exact H|]. apply IH. apply length_compress. exact H.
Qed.

Lemma length_flat_map_8 (l : list Z) : List.length (flat_map (fun w => be_bytes w 8) l) = (8 * List.length l)%nat.
Proof.
  induction l as [|w l IH]; [reflexivity|]. cbn [flat_map List.length]. rewrite length_app, IH, length_be_bytes. lia.
Qed.

Lemma length_sha512 m : List.length (sha512 m) = 64%nat.
Proof.
  unfold sha512. rewrite length_flat_map_8, length_blocks_fold; [reflexivity|].
  unfold H0. rewrite length_map. vm_compute. reflexivity.
Qed.

(** [le_combine] (coqutil, avec [Z.lor]) et [le_to_Z] (spec, somme). *)
Lemma le_to_Z_le_combine (l : list byte) : le_to_Z (mz l) = le_combine l.
Proof.
  induction l as [|b l IH]; [reflexivity|]. cbn [List.map le_to_Z]. rewrite IH.
  change (le_combine (b :: l)) with (Z.lor (byte.unsigned b) (Z.shiftl (le_combine l) 8)).
  pose proof (byte.unsigned_range b) as Hb.
  rewrite lor_shiftl_add by (first [lia | (change (2 ^ 8) with 256 in *; lia)]).
  change (2 ^ 8) with 256. reflexivity.
Qed.

Lemma take_app_exact (xs ys : list Z) n : List.length xs = n -> take n (xs ++ ys) = xs.
Proof.
  intros <-. induction xs as [|x xs IH]; [reflexivity|]. cbn [List.length app take]. rewrite IH. reflexivity.
Qed.
Lemma drop_app_exact (xs ys : list Z) n : List.length xs = n -> drop n (xs ++ ys) = ys.
Proof.
  intros <-. induction xs as [|x xs IH]; [reflexivity|]. cbn [List.length app drop]. rewrite IH. reflexivity.
Qed.

(** Drapeaux 0/1 : et logique. *)
Lemma flag_and (a b : bits 32) : (u a = 0 \/ u a = 1) -> (u b = 0 \/ u b = 1) ->
  (u (Zmod.and a b) = 0 \/ u (Zmod.and a b) = 1) /\ (u (Zmod.and a b) = 1 <-> u a = 1 /\ u b = 1).
Proof.
  intros Ha Hb. rewrite bits.unsigned_and.
  destruct Ha as [Ha|Ha]; rewrite Ha; destruct Hb as [Hb|Hb]; rewrite Hb; cbn; split; try (left; reflexivity); try (right; reflexivity);
    split; intros H; try discriminate; try (destruct H as [H _]; discriminate); try (destruct H as [_ H]; discriminate); try (split; reflexivity); try reflexivity.
Qed.

(** Combinaison finale. *)
Lemma verify_core (Rb Ab Mb Sb : list byte) (okS okD okE ok : bits 32) (Rp Ap Lp Rq : point) (kw : Z) :
  List.length Rb = 32%nat -> List.length Ab = 32%nat -> List.length Sb = 32%nat ->
  (u okS = 0 \/ u okS = 1) -> (u okS = 1 <-> le_combine Sb < Ed25519.L) ->
  (u okD = 0 \/ u okD = 1) ->
  (if u okD =? 1 then decode_point (mz Rb) = Some Rp /\ decode_point (mz Ab) = Some Ap
   else decode_point (mz Rb) = None \/ decode_point (mz Ab) = None) ->
  kw = le_to_Z (sha512 (mz Rb ++ mz Ab ++ mz Mb)) mod Ed25519.L ->
  Lp = pmul 8 (pmul (le_combine Sb) Ed25519.B) ->
  Rq = pmul 8 (padd Rp (pmul kw Ap)) ->
  (u okE = 0 \/ u okE = 1) -> (u okE = 1 <-> peq Lp Rq = true) ->
  u ok = Z.land (Z.land (u okS) (u okD)) (u okE) ->
  (u ok = 0 \/ u ok = 1) /\ (u ok = 1 <-> Ed25519.verify (mz Ab) (mz Mb) (mz Rb ++ mz Sb) = true).
Proof.
  intros HR HA HS HoS HiS HoD HD Hk HL HRq HoE HiE Hok.
  assert (Hfl : negb (Nat.eqb (List.length (mz Ab)) 32 && Nat.eqb (List.length (mz Rb ++ mz Sb)) 64) = false).
  { rewrite length_map, HA, length_app, !length_map, HR, HS. reflexivity. }
  assert (Ht : take 32 (mz Rb ++ mz Sb) = mz Rb) by (apply take_app_exact; rewrite length_map; exact HR).
  assert (Hd : drop 32 (mz Rb ++ mz Sb) = mz Sb) by (apply drop_app_exact; rewrite length_map; exact HR).
  unfold Ed25519.verify. rewrite Hfl, Ht, Hd. cbv iota.
  assert (Hland : forall a b : Z, (a = 0 \/ a = 1) -> (b = 0 \/ b = 1) -> (Z.land a b = 0 \/ Z.land a b = 1) /\ (Z.land a b = 1 <-> a = 1 /\ b = 1)).
  { intros a b [Ha|Ha] [Hb|Hb]; subst; vm_compute; lia. }
  destruct (Hland (u okS) (u okD) HoS HoD) as [HoSD HiSD].
  destruct (Hland (Z.land (u okS) (u okD)) (u okE) HoSD HoE) as [Ho1 Hi1].
  rewrite Hok. split; [exact Ho1|]. rewrite Hi1, HiSD.
  destruct (u okD =? 1) eqn:ED.
  - apply Z.eqb_eq in ED. destruct HD as [HDR HDA]. rewrite HDA, HDR.
    rewrite le_to_Z_le_combine.
    destruct (le_combine Sb >=? Ed25519.L) eqn:EL.
    + apply Z.geb_le in EL. split; [|intros H; discriminate H].
      intros [[H1 _] _]. apply HiS in H1. lia.
    + assert (Hn : ~ Ed25519.L <= le_combine Sb) by (intro H; apply Z.geb_le in H; rewrite EL in H; discriminate H).
      assert (Hs1 : u okS = 1) by (apply HiS; lia).
      rewrite <- Hk, <- HL, <- HRq.
      split; intros H.
      * destruct H as [[_ _] He]. apply HiE in He. exact He.
      * split; [split; [exact Hs1|exact ED]|]. apply HiE. exact H.
  - apply Z.eqb_neq in ED. assert (Hz : u okD = 0) by (destruct HoD as [H|H]; [exact H|contradiction]).
    destruct HD as [HD|HD]; rewrite HD;
      [ destruct (decode_point (mz Ab)) | idtac ];
      (split; [ intros [[_ H] _]; lia | intros H; discriminate H ]).
Qed.
Print Assumptions verify_core.
Print Assumptions length_sha512.
Print Assumptions le_to_Z_le_combine.
