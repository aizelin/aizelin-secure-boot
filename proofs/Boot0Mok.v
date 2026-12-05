(** Jalon 6a (iii), MOK de [s_call], étapes (4) et (5) : permutation de trois tableaux d'octets dans la mémoire séparée de
    [VerifyPre], puis [s_call_ok]. *)
From Stdlib Require Import ZArith Lia List Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array bedrock2.ArrayCasts bedrock2.FE310CSemantics.
From AizelinSB Require Import Ed25519 Sha512Mem.
Require Import coqutil.Word.Bitwidth32.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519.
From AizelinSB Require Sha512 Sha512Sched Sha512Mem.
From AizelinSBProofs Require Import Ed25519VerifyMem Ed25519PointZ Ed25519Verify Ed25519Closed Ed25519Table Ed25519ScCheck Boot0Isa Boot0Verify Boot0Call Boot0MokSep.
Local Existing Instance field_parameters.
Local Existing Instance frep25519.
Local Existing Instance frep25519_ok.
Local Existing Instance ext0_ok.
Local Notation F := (Zmod Specs.Field.M).
Import ListNotations.
Local Open Scope Z_scope.
Local Existing Instance Boot0Isa.mem32.
Local Existing Instance Boot0Isa.mem32_ok.

Local Notation u := Zmod.unsigned.
Local Notation word := (bits 32).
Local Notation parr := Sha512Mem.parr.
Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).
Local Notation bytes p bs := (array ptsto (bits.of_Z 32 1) p bs).

Lemma bytes_dom (p : word) (B B' : list byte) (R : mem32 -> Prop) (mH : mem32) :
  (bytes p B * R)%sep mH -> List.length B' = List.length B -> (Z.of_nat (List.length B) <= 2 ^ 32)%Z ->
  forall k, map.get (map.of_list_word_at p B') k <> None -> map.get mH k <> None.
Proof.
  intros H Hl Hb k Hk.
  destruct H as (mB & mR & [Hs _] & HB & HR).
  apply (@array1_iff_eq_of_list_word_at 32 _ byte mem32 mem32_ok p B Hb) in HB.
  cbv [sepclause_of_map] in HB. subst mB. subst mH.
  rewrite map.get_putmany_dec.
  assert (Hdom : map.get (map.of_list_word_at p B) k <> None).
  { rewrite (map.get_of_list_word_at_domain (width:=32) ltac:(lia)) in Hk |- *. rewrite Hl in Hk. tauto. }
  destruct (map.get mR k) eqn:E; [congruence|exact Hdom].
Qed.

Lemma swap_split (p : word) (B B' : list byte) (R : mem32 -> Prop) (m mO mH : mem32) :
  (bytes p B * R)%sep mH -> map.split m mO mH -> List.length B' = List.length B -> (Z.of_nat (List.length B) <= 2 ^ 32)%Z ->
  (bytes p B' * R)%sep (map.putmany mH (map.of_list_word_at p B')) /\
  map.split (map.putmany m (map.of_list_word_at p B')) mO (map.putmany mH (map.of_list_word_at p B')).
Proof.
  intros H Hs Hl Hb. split.
  - exact (bytes_swap p B B' R mH H Hl Hb).
  - exact (split_upd m mO mH _ Hs (bytes_dom p B B' R mH H Hl Hb)).
Qed.

Lemma swap3 (p1 p2 p3 : word) (B1 B2 B3 B1' B2' B3' : list byte) (R : mem32 -> Prop) (m mO mH : mem32) :
  (bytes p1 B1 * (bytes p2 B2 * (bytes p3 B3 * R)))%sep mH -> map.split m mO mH ->
  List.length B1' = List.length B1 -> List.length B2' = List.length B2 -> List.length B3' = List.length B3 ->
  (Z.of_nat (List.length B1) <= 2 ^ 32)%Z -> (Z.of_nat (List.length B2) <= 2 ^ 32)%Z -> (Z.of_nat (List.length B3) <= 2 ^ 32)%Z ->
  exists mH', (bytes p1 B1' * (bytes p2 B2' * (bytes p3 B3' * R)))%sep mH' /\
    map.split (map.putmany (map.putmany (map.putmany m (map.of_list_word_at p1 B1')) (map.of_list_word_at p2 B2'))
                 (map.of_list_word_at p3 B3')) mO mH'.
Proof.
  intros H Hs L1 L2 L3 N1 N2 N3.
  destruct (swap_split p1 B1 B1' _ m mO mH H Hs L1 N1) as (H1 & S1).
  assert (H1' : (bytes p2 B2 * (bytes p1 B1' * (bytes p3 B3 * R)))%sep (map.putmany mH (map.of_list_word_at p1 B1'))) by ecancel_assumption.
  destruct (swap_split p2 B2 B2' _ _ mO _ H1' S1 L2 N2) as (H2 & S2).
  assert (H2' : (bytes p3 B3 * (bytes p1 B1' * (bytes p2 B2' * R)))%sep
                  (map.putmany (map.putmany mH (map.of_list_word_at p1 B1')) (map.of_list_word_at p2 B2'))) by ecancel_assumption.
  destruct (swap_split p3 B3 B3' _ _ mO _ H2' S2 L3 N3) as (H3 & S3).
  eexists. split; [|exact S3]. ecancel_assumption.
Qed.
Print Assumptions swap3.

Lemma bytes_len_bound (l : list byte) (len : word) : u len = Z.of_nat (List.length l) -> (Z.of_nat (List.length l) <= 2 ^ 32)%Z.
Proof. intros H. pose proof (Zmod.unsigned_range len) as R. lia. Qed.

Definition kbytes (ks : list (word * word)) : list byte := lbs (flat_map (fun p => [fst p; snd p]) ks).

Lemma length_kbytes ks : List.length ks = 80%nat -> List.length (kbytes ks) = 640%nat.
Proof.
  intros H. unfold kbytes. rewrite length_lbs.
  assert (E : forall l : list (word * word), List.length (flat_map (fun p => [fst p; snd p]) l) = (2 * List.length l)%nat).
  { induction l as [|x l IH]; [reflexivity|]. cbn [flat_map List.length List.app]. lia. }
  rewrite E, H. reflexivity.
Qed.

Lemma parr_to_bytes (a : word) ks (R : mem32 -> Prop) m : (parr a ks * R)%sep m -> (bytes a (kbytes ks) * R)%sep m.
Proof.
  intros (m1 & m2 & Hs & H1 & H2). exists m1, m2. split; [exact Hs|split; [|exact H2]].
  exact (proj1 (parr_bytes a ks m1) H1).
Qed.

Lemma bytes_to_parr (a : word) ks (R : mem32 -> Prop) m : (bytes a (kbytes ks) * R)%sep m -> (parr a ks * R)%sep m.
Proof.
  intros (m1 & m2 & Hs & H1 & H2). exists m1, m2. split; [exact Hs|split; [|exact H2]].
  exact (proj2 (parr_bytes a ks m1) H1).
Qed.

Lemma reord (A B C R : mem32 -> Prop) m : (C * (A * (B * R)))%sep m -> (A * (B * (C * R)))%sep m.
Proof. intros H. ecancel_assumption. Qed.
Lemma reord' (A B C R : mem32 -> Prop) m : (A * (B * (C * R)))%sep m -> (C * (A * (B * R)))%sep m.
Proof. intros H. ecancel_assumption. Qed.

Lemma flat_back (pbuf pS pC pW : word) (B1 B2 : list byte) (a0 a1 a2 a3 a4 a5 a6 a7 k0 k1 k2 k3 k4 k5 k6 k7 : word) (Dc SQ BX BY BZ BT BK LX LY LZ LT RX RY RZ RT C0 C1 C2 C3 C4 AX AY AZ AT AK T0 T1 S0 S1 S2 S3 U0 U1 V0 V1 V2 V3 W0 W1 : F) (b1 b2 bB c1 c2 cB p1 p2 tb ob : list byte) (ws ss hs ks : list (word*word)) (R : mem32 -> Prop) (m : mem32) :
  (parr (pW .+ 1968) ks * (bytes pbuf B1 * (bytes pS B2 * (Cst pC Dc SQ BX BY BZ BT BK * S8 pW a0 a1 a2 a3 a4 a5 a6 a7 * S8 (pW .+ 32) k0 k1 k2 k3 k4 k5 k6 k7 * PtN (pW .+ 64) LX LY LZ LT * PtN (pW .+ 224) RX RY RZ RT * CbN (pW .+ 384) C0 C1 C2 C3 C4 * CbN (pW .+ 584) AX AY AZ AT AK * DecW (pW .+ 784) T0 T1 S0 S1 S2 S3 b1 b2 bB * PeqW (pW .+ 1120) W0 W1 p1 p2 * parr (pW .+ 1264) ws * parr (pW .+ 1904) ss * parr (pW .+ 2608) hs * bytes (pW .+ 2672) tb * bytes (pW .+ 2928) ob * DecW (pW .+ 2992) U0 U1 V0 V1 V2 V3 c1 c2 cB * R)%sep)))%sep m -> (bytes pbuf B1 * bytes pS B2 * Cst pC Dc SQ BX BY BZ BT BK * S8 pW a0 a1 a2 a3 a4 a5 a6 a7 * S8 (pW .+ 32) k0 k1 k2 k3 k4 k5 k6 k7 * PtN (pW .+ 64) LX LY LZ LT * PtN (pW .+ 224) RX RY RZ RT * CbN (pW .+ 384) C0 C1 C2 C3 C4 * CbN (pW .+ 584) AX AY AZ AT AK * DecW (pW .+ 784) T0 T1 S0 S1 S2 S3 b1 b2 bB * PeqW (pW .+ 1120) W0 W1 p1 p2 * parr (pW .+ 1264) ws * parr (pW .+ 1904) ss * parr (pW .+ 1968) ks * parr (pW .+ 2608) hs * bytes (pW .+ 2672) tb * bytes (pW .+ 2928) ob * DecW (pW .+ 2992) U0 U1 V0 V1 V2 V3 c1 c2 cB * R)%sep m.
Proof. intros H. ecancel_assumption. Qed.

Lemma flat_fwd (pbuf pS pC pW : word) (B1 B2 : list byte) (a0 a1 a2 a3 a4 a5 a6 a7 k0 k1 k2 k3 k4 k5 k6 k7 : word) (Dc SQ BX BY BZ BT BK LX LY LZ LT RX RY RZ RT C0 C1 C2 C3 C4 AX AY AZ AT AK T0 T1 S0 S1 S2 S3 U0 U1 V0 V1 V2 V3 W0 W1 : F) (b1 b2 bB c1 c2 cB p1 p2 tb ob : list byte) (ws ss hs ks : list (word*word)) (R : mem32 -> Prop) (m : mem32) :
  (bytes pbuf B1 * bytes pS B2 * Cst pC Dc SQ BX BY BZ BT BK * S8 pW a0 a1 a2 a3 a4 a5 a6 a7 * S8 (pW .+ 32) k0 k1 k2 k3 k4 k5 k6 k7 * PtN (pW .+ 64) LX LY LZ LT * PtN (pW .+ 224) RX RY RZ RT * CbN (pW .+ 384) C0 C1 C2 C3 C4 * CbN (pW .+ 584) AX AY AZ AT AK * DecW (pW .+ 784) T0 T1 S0 S1 S2 S3 b1 b2 bB * PeqW (pW .+ 1120) W0 W1 p1 p2 * parr (pW .+ 1264) ws * parr (pW .+ 1904) ss * parr (pW .+ 1968) ks * parr (pW .+ 2608) hs * bytes (pW .+ 2672) tb * bytes (pW .+ 2928) ob * DecW (pW .+ 2992) U0 U1 V0 V1 V2 V3 c1 c2 cB * R)%sep m -> (parr (pW .+ 1968) ks * (bytes pbuf B1 * (bytes pS B2 * (Cst pC Dc SQ BX BY BZ BT BK * S8 pW a0 a1 a2 a3 a4 a5 a6 a7 * S8 (pW .+ 32) k0 k1 k2 k3 k4 k5 k6 k7 * PtN (pW .+ 64) LX LY LZ LT * PtN (pW .+ 224) RX RY RZ RT * CbN (pW .+ 384) C0 C1 C2 C3 C4 * CbN (pW .+ 584) AX AY AZ AT AK * DecW (pW .+ 784) T0 T1 S0 S1 S2 S3 b1 b2 bB * PeqW (pW .+ 1120) W0 W1 p1 p2 * parr (pW .+ 1264) ws * parr (pW .+ 1904) ss * parr (pW .+ 2608) hs * bytes (pW .+ 2672) tb * bytes (pW .+ 2928) ob * DecW (pW .+ 2992) U0 U1 V0 V1 V2 V3 c1 c2 cB * R)%sep)))%sep m.
Proof. intros H. ecancel_assumption. Qed.

Lemma VerifyPre_swap (mH0 m0 mO : mem32) pbuf len pS pC pW (Rb Ab Mb Sb Rb' Ab' Mb' Sb' : list byte) (ks' : list (word * word)) :
  VerifyPre mH0 pbuf len pS pC pW Rb Ab Mb Sb -> map.split m0 mO mH0 ->
  List.length Rb' = 32%nat -> List.length Ab' = 32%nat -> List.length Sb' = 32%nat -> List.length Mb' = List.length Mb ->
  List.length ks' = 80%nat -> Sha512Sched.vals ks' = Sha512.K ->
  exists mH', VerifyPre mH' pbuf len pS pC pW Rb' Ab' Mb' Sb' /\ 
    map.split (map.putmany (map.putmany (map.putmany m0 (map.of_list_word_at pbuf (Rb' ++ Ab' ++ Mb')))
                 (map.of_list_word_at pS Sb')) (map.of_list_word_at (pW .+ 1968) (kbytes ks'))) mO mH'.
Proof.
  intros Hp Hs L1 L2 L3 L4 L5 L6.
  unfold VerifyPre in Hp.
  destruct Hp as (a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & Dc & SQ & BX & BY & BZ & BT & BK & LX & LY & LZ & LT & RX & RY & RZ & RT & C0 & C1 & C2 & C3 & C4 & AX & AY & AZ & AT & AK & T0 & T1 & S0 & S1 & S2 & S3 & U0 & U1 & V0 & V1 & V2 & V3 & W0 & W1 & b1 & b2 & bB & c1 & c2 & cB & p1 & p2 & tb & ob & ws & ss & ks & hs & R & Hsep & Hl1 & Hl2 & Hl3 & Hlen & Hb1 & Hb2 & HbB & Hc1 & Hc2 & HcB & Hp1 & Hp2 & Hob & Hws & Hss & Hks & Hhs & Htb & HK & Hd & Hsq & HB & HBK).
  apply flat_fwd in Hsep. apply parr_to_bytes in Hsep.
  pose proof (reord _ _ _ _ _ Hsep) as Hsep2.
  assert (Hlb : List.length (Rb' ++ Ab' ++ Mb') = List.length (Rb ++ Ab ++ Mb)) by (rewrite !List.length_app; lia).
  pose proof (length_kbytes _ Hks) as Hk1. pose proof (length_kbytes _ L5) as Hk2.
  destruct (swap3 pbuf pS (pW .+ 1968) (Rb ++ Ab ++ Mb) Sb (kbytes ks) (Rb' ++ Ab' ++ Mb') Sb' (kbytes ks') _ m0 mO mH0 Hsep2 Hs Hlb
              ltac:(lia) ltac:(lia) (bytes_len_bound _ _ Hlen) ltac:(lia) ltac:(lia)) as (mH' & Hsw & Hss').
  exists mH'. split; [|exact Hss'].
  unfold VerifyPre.
  exists a0, a1, a2, a3, a4, a5, a6, a7, k0, k1, k2, k3, k4, k5, k6, k7, Dc, SQ, BX, BY, BZ, BT, BK, LX, LY, LZ, LT, RX, RY, RZ, RT, C0, C1, C2, C3, C4, AX, AY, AZ, AT, AK, T0, T1, S0, S1, S2, S3, U0, U1, V0, V1, V2, V3, W0, W1, b1, b2, bB, c1, c2, cB, p1, p2, tb, ob, ws, ss, ks', hs, R.
  split.
  - apply flat_back. apply bytes_to_parr. exact (reord' _ _ _ _ _ Hsw).
  - repeat split; try assumption.
    + rewrite Hlen. rewrite Hlb. reflexivity.
Qed.
