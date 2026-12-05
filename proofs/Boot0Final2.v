(** Jalon 6a (iii), fin : exécution de [boot0] de l'indice 0 à l'indice 60 ([s_call]) et description de la mémoire. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.SortedListZ.
Require Import coqutil.Word.LittleEndianList coqutil.Map.OfListWord coqutil.Map.Properties coqutil.Word.Properties.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Platform.Minimal riscv.Platform.Run riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
From AizelinSBProofs Require Import Boot0Isa Boot0Steps Boot0Loop Boot0Copy Boot0Inst Boot0Inst2 Boot0Inst3 Boot0Inst4 Boot0Bytes Boot0Final.
From AizelinSBProofs Require Boot0 Boot0Safe.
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

Lemma st_trans a b (s s1 s2 : RM) : Boot0Safe.steps RM stepf a s = Some s1 -> Boot0Safe.steps RM stepf b s1 = Some s2 ->
  Boot0Safe.steps RM stepf (a + b) s = Some s2.
Proof. intros E1 E2. rewrite (Boot0Safe.steps_plus RM stepf a b), E1. exact E2. Qed.

Lemma boot0_run (m0 : mem32) (x0 : @XAddrs 32) (HC : CodeF m0 x0) (regs : regs32) log k (s0 : seg) (l : list seg) :
  let L := s0 :: l in let n := Z.of_nat (length L) in
  Present m0 16384 32768 ->
  (forall a, Boot0.KC <= a < Boot0.KC + 640 -> exists b, map.get m0 (W a) = Some b) ->
  (forall a, Boot0.CRED <= a < Boot0.CRED + 96 -> exists b, map.get m0 (W a) = Some b) ->
  Memory.load_Z m0 (W Boot0.TAB) 4 = Some n ->
  (forall a, Boot0.TAB <= a < Boot0.TAB + 4 + 8 * n -> exists b, map.get m0 (W a) = Some b) ->
  TabAt m0 (Boot0.TAB + 4) L -> SegsOK m0 (Boot0.PBUF + 64 + 4 + 8 * n) L ->
  Boot0.PBUF + 64 + 4 + 8 * n <= 32768 ->
  exists regs' m' x' k' cnt,
    Boot0Safe.steps RM stepf cnt (SM regs (Boot0.addr_of 0) m0 x0 log k) = Some (SM regs' (Boot0.addr_of 60) m' x' log k') /\
    map.get regs' 2 = Some (W 32768) /\ map.get regs' 10 = Some (W Boot0.PBUF) /\
    map.get regs' 11 = Some (W (64 + (4 + 8 * n) + sumlen L)) /\ map.get regs' 12 = Some (W Boot0.PS) /\
    map.get regs' 13 = Some (W Boot0.CST) /\ map.get regs' 14 = Some (W 16384) /\
    Stable m0 m' x0 x' 16384 32768 /\ Present m' 16384 32768 /\
    bytesZ m' Boot0.PBUF (64 + ((4 + 8 * n) + sumlen L)) =
      bytesZ m0 Boot0.CRED 64 ++ (bytesZ m0 Boot0.TAB (4 + 8 * n) ++ concat (List.map (fun p : Z * Z => bytesZ m0 (fst p) (snd p)) L)) /\
    bytesZ m' Boot0.PS 32 = bytesZ m0 (Boot0.CRED + 64) 32 /\
    bytesZ m' (Boot0.PW + 1968) 640 = bytesZ m0 Boot0.KC 640 /\
    exists m1 m2 m3 m4, Chain m0 m1 m2 m3 m4 m' n L.
Proof.
  intros L n HP HK HR Hld HT HTab HO Hd4.
  pose proof KC_val as KV. pose proof CRED_val as CV. pose proof TAB_val as TV. pose proof PBUF_val as PV. pose proof PS_val as SV.
  assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
  assert (Hn1 : 1 <= n) by (subst n L; cbn [length]; lia).
  assert (Hn2 : n < 2 ^ 20) by (assert (2 ^ 20 = 1048576) by reflexivity; lia).
  destruct (segK m0 x0 HC m0 x0 regs log k (Stable_refl m0 x0 16384 32768) HP HK)
    as (regs1 & m1 & x1 & k1 & E1 & G2 & G5 & G6 & G7 & Fr1 & C1 & S1 & P1).
  destruct (segRA m0 x0 HC m1 x1 regs1 log k1 S1 P1 ltac:(intros a Ha; apply HR; lia))
    as (regs2 & m2 & x2 & k2 & E2 & H5 & H6 & H7 & Fr2 & C2 & S2 & P2).
  destruct (segS m0 x0 HC m2 x2 regs2 log k2 H5 S2 P2 ltac:(intros a Ha; apply HR; lia))
    as (regs3 & m3 & x3 & k3 & E3 & J5 & J30 & J31 & Fr3 & C3 & S3 & P3).
  assert (J6 : map.get regs3 6 = Some (W (Boot0.PBUF + 64))) by (rewrite Fr3 by lia; exact H6).
  destruct (segT m0 x0 HC m3 x3 regs3 log k3 n (Boot0.PBUF + 64) ltac:(lia) Hld S3 P3 HT J6 ltac:(lia) ltac:(lia))
    as (regs4 & m4 & x4 & k4 & E4 & K5 & K6 & K7 & Fr4 & C4 & S4 & P4).
  destruct (stageUa m4 x4 regs4 log k4 (CodeF_stable m0 m4 x0 x4 S4 HC)) as (regs5 & k5 & E5 & L5 & Fr5).
  assert (L6 : map.get regs5 6 = Some (W (Boot0.PBUF + 64 + 4 + 8 * n))) by (rewrite Fr5 by lia; replace (Boot0.PBUF + 64 + 4 + 8 * n) with (Boot0.PBUF + 64 + 4 + 8 * n) by lia; exact K6).
  assert (L7 : map.get regs5 7 = Some (W (Boot0.TAB + 4 + 8 * Z.of_nat (length L)))) by (rewrite Fr5 by lia; exact K7).
  assert (Hnl : Z.of_nat (length (s0 :: l)) = n) by reflexivity.
  destruct (outer_run m0 x0 HC l s0 m4 x4 regs5 log k5 (Boot0.TAB + 4) (Boot0.PBUF + 64 + 4 + 8 * n) ltac:(lia) ltac:(lia) S4 P4 HTab HO L5 L6 L7)
    as (regs6 & m6 & x6 & k6 & cnt6 & E6 & A5 & A6 & A7 & Fr6 & CS & S6 & P6).
  destruct (stageV m6 x6 regs6 log k6 (Boot0.PBUF + 64 + 4 + 8 * n + sumlen L) (CodeF_stable m0 m6 x0 x6 S6 HC) A6)
    as (regs7 & k7 & E7 & V10 & V11 & V12 & V13 & V14 & FrV).
  assert (R2 : map.get regs7 2 = Some (W 32768)).
  { rewrite FrV by lia. rewrite Fr6 by lia. rewrite Fr5 by lia. rewrite Fr4 by lia. rewrite Fr3 by lia.
    rewrite Fr2 by lia. exact G2. }
  assert (Hch : Chain m0 m1 m2 m3 m4 m6 n L) by exact (conj C1 (conj C2 (conj C3 (conj C4 CS)))).
  destruct (chain_bytes m0 m1 m2 m3 m4 m6 n L ltac:(lia) Hd4 Hch (SameOut_of_Stable _ _ _ _ S1) (SameOut_of_Stable _ _ _ _ S2)
              (SameOut_of_Stable _ _ _ _ S3) (SameOut_of_Stable _ _ _ _ S4) HO) as (B1 & B2 & B3).
  exists regs7, m6, x6, k7.
  eexists.
  refine (conj _ (conj R2 (conj V10 (conj _ (conj V12 (conj V13 (conj V14 (conj S6 (conj P6 (conj B1 (conj B2 (conj B3 (ex_intro _ m1 (ex_intro _ m2 (ex_intro _ m3 (ex_intro _ m4 Hch)))))))))))))))).
  - eapply st_trans; [exact E1|]. eapply st_trans; [exact E2|]. eapply st_trans; [exact E3|]. eapply st_trans; [exact E4|].
    eapply st_trans; [exact E5|]. eapply st_trans; [exact E6|]. exact E7.
  - rewrite V11. do 2 f_equal. lia.
Qed.
Print Assumptions boot0_run.
