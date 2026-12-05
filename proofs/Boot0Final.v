(** Jalon 6a (iii), fin : de l'état initial de [boot0] jusqu'à [s_call] (index 60) ; mémoire décrite par listes d'octets. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties coqutil.Word.Properties.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
From AizelinSBProofs Require Import Boot0Isa Boot0Steps Boot0Loop Boot0Copy Boot0Inst Boot0Inst2 Boot0Inst3 Boot0Inst4 Boot0Bytes.
From AizelinSBProofs Require Boot0.
Open Scope Z_scope.
Local Existing Instance Boot0Copy.mem32.
Local Existing Instance Boot0Copy.mem32_ok.
Local Existing Instance Boot0Copy.regs32.
Local Existing Instance Boot0Copy.regs32_ok.
Local Arguments W : simpl never.
Local Arguments map.get : simpl never.
Local Arguments Boot0.KC : simpl never. Local Arguments Boot0.CRED : simpl never. Local Arguments Boot0.TAB : simpl never.
Local Arguments Boot0.CST : simpl never. Local Arguments Boot0.PBUF : simpl never. Local Arguments Boot0.PS : simpl never.
Local Arguments Boot0.PW : simpl never.

Lemma PW_val : Boot0.PW = 16384. Proof. vm_compute. reflexivity. Qed.

Definition SameOut (m0 m : mem32) : Prop :=
  forall a, 0 <= a < 2 ^ 32 -> ~ (16384 <= a < 32768) -> map.get m (W a) = map.get m0 (W a).

Lemma SameOut_of_Stable m0 m x0 x : Stable m0 m x0 x 16384 32768 -> SameOut m0 m.
Proof. intros (H & _). exact H. Qed.

Lemma same_bytes m0 m s n : SameOut m0 m -> 0 <= s -> s + n <= 2 ^ 32 -> (s + n <= 16384 \/ 32768 <= s) ->
  bytesZ m s n = bytesZ m0 s n.
Proof.
  intros H Hs1 Hs2 Hs3. apply bytesZ_ext. intros i Hi. apply H; lia.
Qed.

Lemma same_map m0 m : SameOut m0 m -> forall r d, SegsOK m0 d r ->
  List.map (fun p : Z * Z => bytesZ m (fst p) (snd p)) r = List.map (fun p : Z * Z => bytesZ m0 (fst p) (snd p)) r.
Proof.
  intros HS. induction r as [|(lo, len) r IH]; intros d HO; [reflexivity|].
  destruct HO as (Hlo & Hlen & Hm4 & Hhi & Hz & Hd1 & Hd2 & Hsrc & HO).
  cbn [List.map fst snd]. f_equal.
  - apply same_bytes; [exact HS | lia | lia | lia].
  - exact (IH _ HO).
Qed.

Definition Chain (m0 m1 m2 m3 m4 m5 : mem32) (n : Z) (l : list seg) : Prop :=
  CopyProp m0 m1 Boot0.KC (16384 + 1968) 160 /\ CopyProp m1 m2 Boot0.CRED Boot0.PBUF 16 /\
  CopyProp m2 m3 (Boot0.CRED + 64) Boot0.PS 8 /\ CopyProp m3 m4 Boot0.TAB (Boot0.PBUF + 64) (2 * n + 1) /\
  CopyS m4 m5 (Boot0.PBUF + 64 + 4 + 8 * n) l.

Lemma chain_bytes m0 m1 m2 m3 m4 m5 n l : 0 <= n -> Boot0.PBUF + 64 + 4 + 8 * n <= 32768 ->
  Chain m0 m1 m2 m3 m4 m5 n l -> SameOut m0 m1 -> SameOut m0 m2 -> SameOut m0 m3 -> SameOut m0 m4 ->
  SegsOK m0 (Boot0.PBUF + 64 + 4 + 8 * n) l ->
  bytesZ m5 Boot0.PBUF (64 + ((4 + 8 * n) + sumlen l)) =
    bytesZ m0 Boot0.CRED 64 ++ (bytesZ m0 Boot0.TAB (4 + 8 * n) ++ concat (List.map (fun p : Z * Z => bytesZ m0 (fst p) (snd p)) l)) /\
  bytesZ m5 Boot0.PS 32 = bytesZ m0 (Boot0.CRED + 64) 32 /\
  bytesZ m5 (Boot0.PW + 1968) 640 = bytesZ m0 Boot0.KC 640.
Proof.
  intros Hn Hd (C1 & C2 & C3 & C4 & C5) S1 S2 S3 S4 HO.
  pose proof KC_val as KV. pose proof CRED_val as CV. pose proof TAB_val as TV. pose proof PBUF_val as PV. pose proof PS_val as SV.
  pose proof PW_val as WV.
  pose proof (sumlen_nn m0 l _ HO) as Hsl.
  assert (Hd4 : Boot0.PBUF + 64 + 4 + 8 * n <= 2 ^ 32) by (assert (2 ^ 32 = 4294967296) by reflexivity; lia).
  assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
  (* tampon : trois morceaux *)
  assert (Hq : forall k, Boot0.PBUF + 64 + 4 + 8 * n <= k -> True) by (intros; exact I). clear Hq.
  assert (F5 : forall e k, 0 <= e -> e + k <= Boot0.PBUF + 64 + 4 + 8 * n -> bytesZ m5 e k = bytesZ m4 e k)
    by (intros e k He Hk; exact (copyS_frame l m0 m4 m5 _ e k C5 HO He Hk Hd4)).
  assert (F4 : forall e k, 0 <= e -> e + k <= Boot0.PBUF + 64 -> bytesZ m4 e k = bytesZ m3 e k)
    by (intros e k He Hk; exact (copy_frame m3 m4 Boot0.TAB (Boot0.PBUF + 64) (2 * n + 1) e k C4 (or_introl Hk) He ltac:(lia))).
  assert (D1 : Boot0.PS + 4 * 8 <= Boot0.PBUF) by lia.
  assert (D2 : Boot0.PW + 1968 + 640 <= Boot0.PS) by lia.
  assert (D3 : Boot0.PW + 1968 + 640 <= Boot0.PBUF) by lia.
  refine (conj _ (conj _ _)).
  - rewrite (bytesZ_app m5 Boot0.PBUF 64 ((4 + 8 * n) + sumlen l)) by lia.
    rewrite (bytesZ_app m5 (Boot0.PBUF + 64) (4 + 8 * n) (sumlen l)) by lia.
    f_equal.
    + rewrite (F5 Boot0.PBUF 64 ltac:(lia) ltac:(lia)), (F4 Boot0.PBUF 64 ltac:(lia) ltac:(lia)).
      rewrite (copy_frame m2 m3 (Boot0.CRED + 64) Boot0.PS 8 Boot0.PBUF 64 C3 (or_intror D1) ltac:(lia) ltac:(lia)).
      pose proof (copy_bytes m1 m2 Boot0.CRED Boot0.PBUF 16 C2 ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
      replace (4 * 16) with 64 in Hc by lia. rewrite Hc.
      rewrite (same_bytes m0 m1 Boot0.CRED 64 S1) by lia. reflexivity.
    + f_equal.
      * rewrite (F5 (Boot0.PBUF + 64) (4 + 8 * n) ltac:(lia) ltac:(lia)).
        pose proof (copy_bytes m3 m4 Boot0.TAB (Boot0.PBUF + 64) (2 * n + 1) C4 ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
        replace (4 * (2 * n + 1)) with (4 + 8 * n) in Hc by lia. rewrite Hc.
        rewrite (same_bytes m0 m3 Boot0.TAB (4 + 8 * n) S3) by lia. reflexivity.
      * replace (Boot0.PBUF + 64 + (4 + 8 * n)) with (Boot0.PBUF + 64 + 4 + 8 * n) by lia.
        rewrite (copyS_bytes l m0 m4 m5 _ C5 HO).
        rewrite (same_map m0 m4 S4 l _ HO). reflexivity.
  - rewrite (F5 Boot0.PS 32 ltac:(lia) ltac:(lia)), (F4 Boot0.PS 32 ltac:(lia) ltac:(lia)).
    pose proof (copy_bytes m2 m3 (Boot0.CRED + 64) Boot0.PS 8 C3 ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
    replace (4 * 8) with 32 in Hc by lia. rewrite Hc.
    rewrite (same_bytes m0 m2 (Boot0.CRED + 64) 32 S2) by lia. reflexivity.
  - rewrite (F5 (Boot0.PW + 1968) 640 ltac:(lia) ltac:(lia)), (F4 (Boot0.PW + 1968) 640 ltac:(lia) ltac:(lia)).
    rewrite (copy_frame m2 m3 (Boot0.CRED + 64) Boot0.PS 8 (Boot0.PW + 1968) 640 C3 (or_introl D2) ltac:(lia) ltac:(lia)).
    rewrite (copy_frame m1 m2 Boot0.CRED Boot0.PBUF 16 (Boot0.PW + 1968) 640 C2 (or_introl D3) ltac:(lia) ltac:(lia)).
    pose proof (copy_bytes m0 m1 Boot0.KC (16384 + 1968) 160 C1 ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
    replace (4 * 160) with 640 in Hc by lia. replace (Boot0.PW + 1968) with (16384 + 1968) by lia. exact Hc.
Qed.
Print Assumptions chain_bytes.
