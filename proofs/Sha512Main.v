(** SHA-512 complet : remplissage, blocs entiers, bloc final, sortie. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array bedrock2.ZnWords.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte coqutil.Map.Properties.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String.
Import ListNotations.
From AizelinSB Require Import Sha512 Sha512Bits Sha512Spec Sha512Pad Sha512Code Sha512Mem Sha512Prims Sha512Block Sha512Steps Sha512Sched Sha512Round Sha512Fold Sha512Loop Sha512Compress Sha512Tail.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Definition H0pairs : list (bits 32 * bits 32) :=
  [(bits.of_Z 32 0x6a09e667, bits.of_Z 32 0xf3bcc908); (bits.of_Z 32 0xbb67ae85, bits.of_Z 32 0x84caa73b);
   (bits.of_Z 32 0x3c6ef372, bits.of_Z 32 0xfe94f82b); (bits.of_Z 32 0xa54ff53a, bits.of_Z 32 0x5f1d36f1);
   (bits.of_Z 32 0x510e527f, bits.of_Z 32 0xade682d1); (bits.of_Z 32 0x9b05688c, bits.of_Z 32 0x2b3e6c1f);
   (bits.of_Z 32 0x1f83d9ab, bits.of_Z 32 0xfb41bd6b); (bits.of_Z 32 0x5be0cd19, bits.of_Z 32 0x137e2179)].

Lemma H0pairs_ok : vals H0pairs = Sha512.H0.
Proof. vm_compute. reflexivity. Qed.

Definition Keep (P : Prop) : Prop := P.
Definition mz (bs : list Init.Byte.byte) : list Z := List.map byte.unsigned bs.

Lemma pbyte_val (bytes : list Init.Byte.byte) (j : nat) : (j < 300)%nat ->
  byte.unsigned (pbyte j (List.length (skipn (128 * nfull (mz bytes)) bytes)) (skipn (128 * nfull (mz bytes)) bytes))
  = nth j (Pre (mz bytes) ++ repeat_z 0 300) 0.
Proof.
  intros Hj. set (sb := skipn (128 * nfull (mz bytes)) bytes).
  assert (Hmsb : skipn (128 * nfull (mz bytes)) (mz bytes) = List.map byte.unsigned sb)
    by (unfold sb, mz; rewrite skipn_map; reflexivity).
  unfold pbyte, Pre. rewrite Hmsb.
  assert (Hd : byte.unsigned dbyte = 0) by (unfold dbyte; vm_compute; reflexivity).
  destruct (Nat.ltb_spec j (List.length sb)).
  - rewrite app_nth1 by (rewrite length_app, length_map; simpl; lia).
    rewrite app_nth1 by (rewrite length_map; lia).
    pose proof (map_nth byte.unsigned sb dbyte j) as E. rewrite Hd in E. rewrite <-E. reflexivity.
  - destruct (Nat.eqb_spec j (List.length sb)).
    + subst j. rewrite app_nth1 by (rewrite length_app, length_map; simpl; lia).
      rewrite app_nth2 by (rewrite length_map; lia). rewrite length_map. replace (List.length sb - List.length sb)%nat with 0%nat by lia.
      simpl. vm_compute. reflexivity.
    + vm_compute (byte.unsigned (byte.of_Z 0)).
      rewrite <-List.app_assoc.
      rewrite app_nth2 by (rewrite length_map; lia). rewrite length_map.
      replace (j - List.length sb)%nat with (S (j - List.length sb - 1)) by lia. cbn [app nth].
      repeat rewrite <-List.app_assoc.
      destruct (Nat.ltb_spec (j - List.length sb - 1) (List.length (repeat_z 0 (zeros (mz bytes))))).
      * rewrite app_nth1 by lia. symmetry. apply nth_repeat0.
      * rewrite app_nth2 by lia. symmetry. apply nth_repeat0.
Qed.

Lemma tail_assemble (msgZ : list Z) (tb2 : list Init.Byte.byte) (c0 c1 c2 c3 c4 c5 c6 c7 : Init.Byte.byte) :
  Z.of_nat (List.length msgZ) < 2 ^ 32 ->
  List.length tb2 = 256%nat ->
  (forall i, (i < 128 * nblk msgZ - 8)%nat -> byte.unsigned (nth i tb2 dbyte) = nth i (Pre msgZ ++ repeat_z 0 300) 0) ->
  List.map byte.unsigned [c0; c1; c2; c3] = be_bytes (LenHi msgZ) 4 ->
  List.map byte.unsigned [c4; c5; c6; c7] = be_bytes (LenLo msgZ) 4 ->
  forall i, (i < 128 * nblk msgZ)%nat ->
    byte.unsigned (nth i (firstn (128 * nblk msgZ - 8) tb2 ++ ([c0; c1; c2; c3] ++ ([c4; c5; c6; c7] ++ skipn (128 * nblk msgZ - 8 + 8) tb2))) dbyte) = nth i (Tail msgZ) 0.
Proof.
  intros HL Hl Hpre H1 H2 i Hi.
  pose proof (nblk_bounds msgZ) as Hb. set (k := (128 * nblk msgZ - 8)%nat) in *.
  destruct (Nat.ltb_spec i k).
  - rewrite app_nth1 by (rewrite length_firstn; lia). rewrite nth_firstn. destruct (Nat.ltb_spec i k); [|lia].
    rewrite Hpre by lia. rewrite Tail_low by lia. rewrite app_nth_rep. reflexivity.
  - assert (Hm : (i - k < 8)%nat) by lia.
    assert (Hd : byte.unsigned dbyte = 0) by (unfold dbyte; vm_compute; reflexivity).
    set (m := (i - k)%nat) in *.
    assert (Hr : nth i (Tail msgZ) 0 = nth m (be_bytes (LenHi msgZ) 4 ++ be_bytes (LenLo msgZ) 4) 0).
    { replace i with (k + m)%nat by lia. unfold k. apply Tail_high; lia. }
    rewrite Hr.
    assert (Hlw : nth i (firstn k tb2 ++ ([c0; c1; c2; c3] ++ ([c4; c5; c6; c7] ++ skipn (k + 8) tb2))) dbyte
                 = nth m (([c0; c1; c2; c3] ++ [c4; c5; c6; c7]) ++ skipn (k + 8) tb2) dbyte).
    { rewrite app_nth2 by (rewrite length_firstn; lia). rewrite length_firstn.
      replace (Nat.min k (List.length tb2)) with k by lia. rewrite <-List.app_assoc. reflexivity. }
    rewrite Hlw. rewrite app_nth1 by (simpl; lia).
    pose proof (map_nth byte.unsigned ([c0; c1; c2; c3] ++ [c4; c5; c6; c7]) dbyte m) as E.
    rewrite Hd in E. rewrite <-E. rewrite map_app, H1, H2. reflexivity.
Qed.
Lemma hi_eq (len : bits 32) (msgZ : list Z) : Zmod.unsigned len = Z.of_nat (List.length msgZ) ->
  Zmod.unsigned (Zmod.sru len 29) = LenHi msgZ.
Proof.
  intros H. rewrite Zmod.unsigned_sru by lia. rewrite Z.shiftr_div_pow2 by lia. rewrite H. unfold LenHi.
  replace (2 ^ 32) with (8 * 2 ^ 29) by reflexivity. rewrite Z.div_mul_cancel_l by lia. reflexivity.
Qed.

Lemma lo_eq (len : bits 32) (msgZ : list Z) : Zmod.unsigned len = Z.of_nat (List.length msgZ) ->
  Zmod.unsigned (Zmod.slu len 3) = LenLo msgZ.
Proof.
  intros H. rewrite Zmod.unsigned_slu. rewrite Z.shiftl_mul_pow2 by lia. rewrite H. unfold LenLo. f_equal. lia.
Qed.

Lemma firstn_win (A E1 E2 S : list Init.Byte.byte) (n : nat) :
  List.length A = n -> List.length E1 = 4%nat -> List.length E2 = 4%nat ->
  firstn (n + 8) (A ++ (E1 ++ (E2 ++ S))) = A ++ (E1 ++ E2).
Proof.
  intros HA H1 H2. destruct (list4 E1 H1) as (a & b & c & d & ->). destruct (list4 E2 H2) as (a2 & b2 & c2 & d2 & ->).
  rewrite firstn_app, HA. rewrite (firstn_all2 A) by lia. replace (n + 8 - n)%nat with 8%nat by lia.
  cbn [app firstn]. reflexivity.
Qed.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.


  Global Instance spec_of_sha512 : spec_of "sha512" :=
    fnspec! "sha512" msg len out wp sp kp hp tmp / (bytes ob tb : list Init.Byte.byte)
        (ws ss ks hs : list (word * word)) R,
    { requires k tr m := m =* array ptsto (bits.of_Z 32 1) msg bytes * array ptsto (bits.of_Z 32 1) out ob *
          parr wp ws * parr sp ss * parr kp ks * parr hp hs * array ptsto (bits.of_Z 32 1) tmp tb * R /\
        Zmod.unsigned len = Z.of_nat (List.length bytes) /\ List.length ob = 64%nat /\ List.length ws = 80%nat /\
        List.length ss = 8%nat /\ List.length ks = 80%nat /\ List.length hs = 8%nat /\ List.length tb = 256%nat /\
        vals ks = Sha512.K;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists ob' ws' ss' hs' tb', M =* array ptsto (bits.of_Z 32 1) msg bytes * array ptsto (bits.of_Z 32 1) out ob' *
          parr wp ws' * parr sp ss' * parr kp ks * parr hp hs' * array ptsto (bits.of_Z 32 1) tmp tb' * R /\
        mz ob' = Sha512.sha512 (mz bytes) }.

  Lemma sha512_ok : program_logic_goal_for_function! sha512.
  Proof.
    repeat straightline.
    destruct (list8 hs ltac:(match goal with Hl : Datatypes.length hs = 8%nat |- _ => exact Hl end)) as (s0 & s1 & s2 & s3 & s4 & s5 & s6 & s7 & ->).
    match goal with Hm : (_ ⋆ _)%sep m |- _ => seprewrite_in (parr8 hp s0 s1 s2 s3 s4 s5 s6 s7) Hm end.
    repeat straightline.
    assert (HL : Zmod.unsigned len = Z.of_nat (List.length bytes)) by assumption.
    assert (HmzL : List.length (mz bytes) = List.length bytes) by (unfold mz; apply length_map).
    assert (Hn : Zmod.unsigned n = Z.of_nat (nfull (mz bytes))).
    { subst n. change (Zmod.unsigned 7 mod 2 ^ Z.log2 32) with 7. rewrite Zmod.unsigned_sru by lia.
      rewrite Z.shiftr_div_pow2 by lia. rewrite HL. unfold nfull. rewrite HmzL. rewrite Nat2Z.inj_div. reflexivity. }
    assert (Hr : Zmod.unsigned r = Z.of_nat (List.length bytes mod 128)).
    { subst r. rewrite bits.unsigned_and. rewrite bits.unsigned_of_Z_small by lia.
      replace 127 with (Z.ones 7) by reflexivity. rewrite Z.land_ones by lia. rewrite HL.
      rewrite Nat2Z.inj_mod. reflexivity. }
    assert (Hnb : Zmod.unsigned nb = Z.of_nat (nblk (mz bytes))).
    { subst nb. unfold nblk. rewrite HmzL. rewrite Zmod.unsigned_add. rewrite Hr.
      rewrite bits.unsigned_of_Z_small by lia.
      destruct (Nat.ltb_spec 111 (List.length bytes mod 128)) as [Hc|Hc].
      - assert (Hlt: (Zmod.unsigned (111 : word) <? Z.of_nat (List.length bytes mod 128))%Z = true).
        { rewrite bits.unsigned_of_Z_small by lia. apply Z.ltb_lt. lia. }
        rewrite Hlt. rewrite bits.unsigned_1 by lia. reflexivity.
      - assert (Hlt: (Zmod.unsigned (111 : word) <? Z.of_nat (List.length bytes mod 128))%Z = false).
        { rewrite bits.unsigned_of_Z_small by lia. apply Z.ltb_ge. lia. }
        rewrite Hlt. rewrite Zmod.unsigned_0. reflexivity. }
    assert (Htl : Zmod.unsigned tl = (128 * Z.of_nat (nblk (mz bytes)))%Z).
    { subst tl. change (Zmod.unsigned 7 mod 2 ^ Z.log2 32) with 7. rewrite Zmod.unsigned_slu, Hnb.
      rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small; [lia|]. unfold nblk. rewrite HmzL.
      split; [lia|]. destruct (Nat.ltb_spec 111 (List.length bytes mod 128)); lia. }
    assert (Hnn : n = bits.of_Z 32 (Z.of_nat (nfull (mz bytes)))) by (rewrite <-(Zmod.of_Z_unsigned n), Hn; reflexivity).
    assert (HNf : (128 * nfull (mz bytes) <= List.length bytes)%nat).
    { unfold nfull. rewrite HmzL. pose proof (Nat.div_mod (List.length bytes) 128 ltac:(lia)). lia. }
    assert (HNf2 : Z.of_nat (nfull (mz bytes)) < 2 ^ 32).
    { unfold nfull. rewrite HmzL. pose proof (uns_range len) as Hlr. rewrite HL in Hlr.
      assert (Hd : (List.length bytes / 128 <= List.length bytes)%nat) by (apply Nat.div_le_upper_bound; lia). lia. }
    eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
      refine (while_counter_var functions _ _ "n" (nfull (mz bytes))
        (fun j m' => exists hs' ws' ss', (array ptsto (bits.of_Z 32 1) msg bytes ⋆ (array ptsto (bits.of_Z 32 1) out ob ⋆ (parr wp ws' ⋆ (parr sp ss' ⋆ (parr kp ks ⋆ (parr hp hs' ⋆ (array ptsto (bits.of_Z 32 1) tmp tb ⋆ R)))))))%sep m' /\
           List.length hs' = 8%nat /\ List.length ws' = 80%nat /\ List.length ss' = 8%nat /\ vals hs' = foldc Sha512.H0 (mz bytes) j)
        HNf2 ?[Hb1] ltac:(discriminate) ?[Hstep1] _ _ _ 0%nat ltac:(lia) ?[Hinv1])].
    4: { (* invariant initial *)
      exists H0pairs, ws, ss.
      split.
      { unfold H0pairs. coqutil.Map.SeparationLogic.seprewrite (parr8 hp (bits.of_Z 32 0x6a09e667, bits.of_Z 32 0xf3bcc908) (bits.of_Z 32 0xbb67ae85, bits.of_Z 32 0x84caa73b) (bits.of_Z 32 0x3c6ef372, bits.of_Z 32 0xfe94f82b) (bits.of_Z 32 0xa54ff53a, bits.of_Z 32 0x5f1d36f1) (bits.of_Z 32 0x510e527f, bits.of_Z 32 0xade682d1) (bits.of_Z 32 0x9b05688c, bits.of_Z 32 0x2b3e6c1f) (bits.of_Z 32 0x1f83d9ab, bits.of_Z 32 0xfb41bd6b) (bits.of_Z 32 0x5be0cd19, bits.of_Z 32 0x137e2179)).
        cbn [fst snd]. ecancel_assumption. }
      repeat split; try assumption. }
    3: { (* corps de la boucle 1 *)
      intros j mA kA trA Hj (hs' & ws' & ss' & Hm & Hl1 & Hl2 & Hl3 & Hv).
      pose proof (nfull_le (mz bytes)) as HNf'. assert (HmzL' : List.length (mz bytes) = List.length bytes) by (unfold mz; apply length_map).
      pose proof (uns_range len) as Hlr0. rewrite HL in Hlr0.
      assert (Hjj : (128 * j + 128 <= List.length bytes)%nat /\ Z.of_nat (128 * j) < 2 ^ 32) by (split; [lia|rewrite Nat2Z.inj_mul; change (Z.of_nat 128) with 128; lia]).
      destruct Hjj as (Hwin & Hj32).
      assert (Hbl : List.length (firstn 128 (skipn (128 * j) bytes)) = 128%nat) by (rewrite length_firstn, length_skipn; lia).
      assert (Hfold : foldc Sha512.H0 (mz bytes) (S j) = Sha512.compress (foldc Sha512.H0 (mz bytes) j) (map byte.unsigned (firstn 128 (skipn (128 * j) bytes)))).
      { rewrite (foldc_step Sha512.H0 (mz bytes) j) by (unfold mz; rewrite length_map; lia).
        unfold mz. rewrite skipn_map, firstn_map. reflexivity. }
      seprewrite_in (bytes_chunk msg bytes (128 * j) 128 Hwin) Hm.
      assert (EW : (msg + Zmod.slu (bits.of_Z 32 (Z.of_nat j)) 7)%Zmod = Zmod.add msg (bits.of_Z 32 (Z.of_nat (128 * j)))).
      { rewrite Nat2Z.inj_mul. apply Zmod.unsigned_inj.
        rewrite !Zmod.unsigned_add, Zmod.unsigned_slu, !bits.unsigned_of_Z.
        rewrite Z.shiftl_mul_pow2 by lia. change (Z.of_nat 128) with 128 in *.
        rewrite (Z.mod_small (Z.of_nat j)) by lia.
        rewrite (Z.mod_small (128 * Z.of_nat j)) by lia.
        rewrite (Z.mod_small (Z.of_nat j * 2 ^ 7)) by lia.
        f_equal. lia. }
      repeat straightline.
      subst args. change (Zmod.unsigned 7 mod 2 ^ Z.log2 32) with 7 in *.
      rewrite EW in *.
      straightline_call.
      { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
        - ecancel_assumption.
        - assumption.
        - exact Hbl.
        - assumption.
        - assumption.
        - assumption.
        - assumption. }
      intros (-> & -> & (kk & Hk) & hs2 & ws2 & ss2 & Hm' & Hl1' & Hl2' & Hl3' & Hv').
      repeat straightline.
      split.
      { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
      split; [reflexivity|].
      split.
      { subst l4 l' t. rewrite map.put_put_same. rewrite of_nat_S. reflexivity. }
      exists hs2, ws2, ss2. split; [|repeat split; try assumption].
      { coqutil.Map.SeparationLogic.seprewrite (bytes_chunk msg bytes (128 * j) 128 Hwin).
        ecancel_assumption. }
      rewrite Hv', Hv, Hfold. reflexivity. }
    2: { rewrite <-Hnn. reflexivity. }
    1: { (* après la boucle 1 *)
      cbv [Morphisms.pointwise_relation Basics.impl].
      intros kq1 tq1 mq1 lq1 ((kx1 & Hk1) & -> & -> & (hs1 & ws1 & ss1 & Hm1 & Hl1 & Hl2 & Hl3 & Hv1)).
      assert (T1 : Tr kq1 k) by (unfold Tr; repeat (match goal with x := _ : list leakage_event |- _ => subst x end); rewrite Hk1; close_trace).
      pose proof (nblk_bounds (mz bytes)) as Hnbb. pose proof (nfull_le (mz bytes)) as HNf0.
      assert (HmzL2 : List.length (mz bytes) = List.length bytes) by (unfold mz; apply length_map).
      pose proof (uns_range len) as Hlr1. rewrite HL in Hlr1.
      assert (KB : Keep (Z.of_nat (128 * nfull (mz bytes)) < 2 ^ 32 /\ Z.of_nat (128 * nblk (mz bytes)) < 2 ^ 32 /\
                         (128 * nfull (mz bytes) <= List.length bytes)%nat)).
      { unfold Keep. repeat split; lia. }
      assert (Etl : tl = bits.of_Z 32 (Z.of_nat (128 * nblk (mz bytes)))) by (rewrite <-(Zmod.of_Z_unsigned tl), Htl, Nat2Z.inj_mul; reflexivity).
      repeat straightline.
      assert (Ebase : base = Zmod.add msg (bits.of_Z 32 (Z.of_nat (128 * nfull (mz bytes))))).
      { destruct KB as (KB1 & KB2 & KB3). subst base. rewrite Hnn. change (Zmod.unsigned 7 mod 2 ^ Z.log2 32) with 7.
        apply Zmod.unsigned_inj. rewrite !Zmod.unsigned_add, Zmod.unsigned_slu, !bits.unsigned_of_Z.
        rewrite Z.shiftl_mul_pow2 by lia. rewrite Nat2Z.inj_mul in KB1 |- *. change (Z.of_nat 128) with 128 in *.
        rewrite (Z.mod_small (Z.of_nat (nfull (mz bytes)))) by lia.
        rewrite (Z.mod_small (128 * Z.of_nat (nfull (mz bytes)))) by lia.
        rewrite (Z.mod_small (Z.of_nat (nfull (mz bytes)) * 2 ^ 7)) by lia.
        f_equal. lia. }
      eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
        refine (while_counter_var functions _ _ "tl" (128 * nblk (mz bytes))
          (fun j m' => exists tb', (array ptsto (bits.of_Z 32 1) msg bytes ⋆ (array ptsto (bits.of_Z 32 1) out ob ⋆ (parr wp ws1 ⋆ (parr sp ss1 ⋆ (parr kp ks ⋆ (parr hp hs1 ⋆ (array ptsto (bits.of_Z 32 1) tmp tb' ⋆ R)))))))%sep m' /\
             List.length tb' = 256%nat /\ forall i, (i < j)%nat -> byte.unsigned (nth i tb' dbyte) = nth i (Pre (mz bytes) ++ repeat_z 0 300) 0)
          ltac:(destruct KB as (_ & KB2 & _); exact KB2) ?[Hb2] ltac:(discriminate) ?[Hstep2] _ _ _ 0%nat ltac:(lia) ?[Hinv2])].
      4: { exists tb. split; [ecancel_assumption|]. split; [assumption|]. intros i Hi. lia. }
      3: { intros j mA kA trA Hj (tb' & Hm & Hlt & Hpre).
        destruct KB as (KB1 & KB2 & KB3).
        assert (KK : Keep ((j < List.length tb')%nat /\ (j < 300)%nat /\ (List.length bytes mod 128 < 128)%nat /\
                           (List.length (skipn (128 * nfull (mz bytes)) bytes) = List.length bytes mod 128)%nat /\ (128 * nfull (mz bytes) <= List.length bytes)%nat /\
                           Z.of_nat j < 2 ^ 32)).
        { unfold Keep. repeat split; try lia.
          all: try (rewrite length_skipn; unfold nfull; rewrite HmzL2; pose proof (Nat.div_mod (List.length bytes) 128 ltac:(lia)); lia). apply Nat.mod_upper_bound; lia. }
        seprewrite_in (bytes_split msg bytes (128 * nfull (mz bytes)) KB3) Hm.
        rewrite <-Ebase in Hm.
        repeat straightline.
        destruct KK as (Kj & Kj3 & Kr & Kl & Kf & Kj32).
        straightline_call.
        { refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
          - ecancel_assumption.
          - exact Kj.
          - reflexivity.
          - rewrite bits.unsigned_of_Z_small by lia. reflexivity.
          - rewrite Hr, Kl. reflexivity.
          - lia. }
        intros (-> & -> & (kk & Hk) & Hm').
        repeat straightline.
        split.
        { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
        split; [reflexivity|].
        split.
        { subst l5 l' t. rewrite map.put_put_same. rewrite of_nat_S. reflexivity. }
        exists (setnth j (pbyte j (List.length (skipn (128 * nfull (mz bytes)) bytes)) (skipn (128 * nfull (mz bytes)) bytes)) tb').
        split; [|split].
        - coqutil.Map.SeparationLogic.seprewrite (bytes_split msg bytes (128 * nfull (mz bytes)) KB3).
          rewrite <-Ebase. ecancel_assumption.
        - rewrite setnth_length; lia.
        - intros i Hi. destruct (Nat.eq_dec i j) as [->|Hne].
          + rewrite nth_setnth_same by lia. apply pbyte_val. exact Kj3.
          + rewrite nth_setnth_other by lia. apply Hpre. lia. }
      2: { rewrite <-Etl. reflexivity. }
      cbv [Morphisms.pointwise_relation Basics.impl].
      intros kq2 tq2 mq2 lq2 ((kx2 & Hk2) & -> & -> & (tb2 & Hm2 & Hlt2 & Hpre2)).
      destruct T1 as (kk1' & Hkk1).
      assert (T2 : Tr kq2 k) by (unfold Tr; repeat (match goal with x := _ : list leakage_event |- _ => subst x end); rewrite Hk2, Hkk1; close_trace).
      destruct KB as (KB1 & KB2 & KB3).
      assert (KC : Keep ((1 <= nblk (mz bytes) <= 2)%nat /\ (128 * nblk (mz bytes) - 8 + 8 <= List.length tb2)%nat)) by (unfold Keep; split; lia).
      destruct KC as (Kc1 & Kc2) eqn:EKC.
      pose proof (bytes_chunk2 tmp tb2 (128 * nblk (mz bytes) - 8) ltac:(lia)) as Hc2.
      seprewrite_in Hc2 Hm2.
      destruct (list4 (firstn 4 (skipn (128 * nblk (mz bytes) - 8) tb2)) ltac:(rewrite length_firstn, length_skipn; lia)) as (b0 & b1 & b2 & b3 & E1).
      destruct (list4 (firstn 4 (skipn (128 * nblk (mz bytes) - 8 + 4) tb2)) ltac:(rewrite length_firstn, length_skipn; lia)) as (b4 & b5 & b6 & b7 & E2).
      rewrite E1, E2 in Hm2.
      assert (EA2 : (tmp + tl - 8)%Zmod = Zmod.add tmp (bits.of_Z 32 (Z.of_nat (128 * nblk (mz bytes) - 8)))).
      { rewrite Etl. apply Zmod.unsigned_inj. rewrite !Zmod.unsigned_sub, !Zmod.unsigned_add, !bits.unsigned_of_Z.
        replace (Z.of_nat (128 * nblk (mz bytes) - 8)) with (Z.of_nat (128 * nblk (mz bytes)) - 8) by lia. change (2 ^ 32) with 4294967296 in *. assert (HX : 128 <= Z.of_nat (128 * nblk (mz bytes)) <= 256) by lia. set (X := Z.of_nat (128 * nblk (mz bytes))) in *; clearbody X. try rewrite (Z.mod_small X) by lia. try rewrite (Z.mod_small (X - 8)) by lia. try rewrite (Z.mod_small 8) by lia. try rewrite (Z.mod_small 4) by lia. try rewrite (Z.mod_small (X - 4)) by lia. try rewrite (Z.mod_small (X - 8 + 4)) by lia. try rewrite Z.add_mod_idemp_r by lia. rewrite Zdiv.Zminus_mod_idemp_l by lia. f_equal. lia. }
      assert (EB2 : (tmp + tl - 4)%Zmod = Zmod.add tmp (bits.of_Z 32 (Z.of_nat (128 * nblk (mz bytes) - 8) + 4))).
      { rewrite Etl. apply Zmod.unsigned_inj. rewrite !Zmod.unsigned_sub, !Zmod.unsigned_add, !bits.unsigned_of_Z.
        replace (Z.of_nat (128 * nblk (mz bytes) - 8) + 4) with (Z.of_nat (128 * nblk (mz bytes)) - 4) by lia. change (2 ^ 32) with 4294967296 in *. assert (HX : 128 <= Z.of_nat (128 * nblk (mz bytes)) <= 256) by lia. set (X := Z.of_nat (128 * nblk (mz bytes))) in *; clearbody X. try rewrite (Z.mod_small X) by lia. try rewrite (Z.mod_small (X - 8)) by lia. try rewrite (Z.mod_small 8) by lia. try rewrite (Z.mod_small 4) by lia. try rewrite (Z.mod_small (X - 4)) by lia. try rewrite (Z.mod_small (X - 8 + 4)) by lia. try rewrite Z.add_mod_idemp_r by lia. rewrite Zdiv.Zminus_mod_idemp_l by lia. f_equal. lia. }
      rewrite <-EA2, <-EB2 in Hm2.
      repeat straightline.
      straightline_call. { ecancel_assumption. }
      intros (-> & -> & (kk3 & Hk3) & d0 & d1 & d2 & d3 & Hm3 & Hd1). repeat straightline.
      straightline_call. { ecancel_assumption. }
      intros (-> & -> & (kk4 & Hk4) & d4 & d5 & d6 & d7 & Hm4 & Hd2). repeat straightline.
      pose proof (nblk_bounds (mz bytes)) as Hnbb3.
      assert (HLz : Z.of_nat (List.length (mz bytes)) < 2 ^ 32) by (rewrite HmzL2; pose proof (uns_range len) as Hlr3; rewrite HL in Hlr3; lia).
      change (Zmod.unsigned 29 mod 2 ^ Z.log2 32) with 29 in Hd1.
      change (Zmod.unsigned 3 mod 2 ^ Z.log2 32) with 3 in Hd2.
      rewrite (hi_eq len (mz bytes)) in Hd1 by (rewrite HmzL2; exact HL).
      rewrite (lo_eq len (mz bytes)) in Hd2 by (rewrite HmzL2; exact HL).
      assert (Hmap3 : forall i, (i < 128 * nblk (mz bytes))%nat ->
        byte.unsigned (nth i (firstn (128 * nblk (mz bytes) - 8) tb2 ++ ([d0; d1; d2; d3] ++ ([d4; d5; d6; d7] ++ skipn (128 * nblk (mz bytes) - 8 + 8) tb2))) dbyte) = nth i (Tail (mz bytes)) 0).
      { apply (tail_assemble (mz bytes) tb2 d0 d1 d2 d3 d4 d5 d6 d7 HLz Hlt2); [|exact Hd1|exact Hd2].
        intros i Hi. apply Hpre2. lia. }
      set (tb3 := firstn (128 * nblk (mz bytes) - 8) tb2 ++ ([d0; d1; d2; d3] ++ ([d4; d5; d6; d7] ++ skipn (128 * nblk (mz bytes) - 8 + 8) tb2))) in *.
      assert (Htb3 : List.length tb3 = 256%nat).
      { unfold tb3. rewrite !length_app, length_firstn, length_skipn. simpl. lia. }
      destruct T2 as (kk2' & Hkk2).
      assert (Enb : nb = bits.of_Z 32 (Z.of_nat (nblk (mz bytes)))) by (rewrite <-(Zmod.of_Z_unsigned nb), Hnb; reflexivity).
      assert (KD : Keep (Z.of_nat (nblk (mz bytes)) < 2 ^ 32 /\ (nblk (mz bytes) <= 2)%nat /\ (List.length (Tail (mz bytes)) = 128 * nblk (mz bytes))%nat)) by (unfold Keep; repeat split; try lia; apply Tail_length).
      repeat straightline.
      eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
        refine (while_counter_var functions _ _ "nb" (nblk (mz bytes))
          (fun j m' => exists hs3 ws3 ss3, (array ptsto (bits.of_Z 32 1) msg bytes ⋆ (array ptsto (bits.of_Z 32 1) out ob ⋆ (parr wp ws3 ⋆ (parr sp ss3 ⋆ (parr kp ks ⋆ (parr hp hs3 ⋆ (array ptsto (bits.of_Z 32 1) tmp tb3 ⋆ R)))))))%sep m' /\
             List.length hs3 = 8%nat /\ List.length ws3 = 80%nat /\ List.length ss3 = 8%nat /\
             vals hs3 = foldc (foldc Sha512.H0 (mz bytes) (nfull (mz bytes))) (Tail (mz bytes)) j)
          ltac:(destruct KD as (KD1 & _); exact KD1) ?[Hb3] ltac:(discriminate) ?[Hstep3] _ _ _ 0%nat ltac:(lia) ?[Hinv3])].
      4: { exists hs1, ws1, ss1. split.
        { unfold tb3. coqutil.Map.SeparationLogic.seprewrite (bytes_join tmp (firstn (128 * nblk (mz bytes) - 8) tb2) [d0; d1; d2; d3] [d4; d5; d6; d7] (skipn (128 * nblk (mz bytes) - 8 + 8) tb2) eq_refl eq_refl).
          rewrite length_firstn, Nat.min_l by lia. rewrite <-EA2, <-EB2. ecancel_assumption. }
        repeat split; try assumption. }
      3: { intros j mA kA trA Hj (hs' & ws' & ss' & Hm & Hl1' & Hl2' & Hl3' & Hv).
        destruct KD as (KD1 & KD2 & KD3).
        assert (KE : Keep ((128 * j + 128 <= List.length tb3)%nat /\ Z.of_nat j < 2 ^ 32 /\ (128 * S j <= List.length (Tail (mz bytes)))%nat)) by (unfold Keep; repeat split; lia).
        destruct KE as (Kw & Kj32 & Kf).
        assert (Hbl : List.length (firstn 128 (skipn (128 * j) tb3)) = 128%nat) by (rewrite length_firstn, length_skipn; lia).
        assert (Hblk : List.map byte.unsigned (firstn 128 (skipn (128 * j) tb3)) = firstn 128 (skipn (128 * j) (Tail (mz bytes)))).
        { apply list_ext_nth with (d := 0).
          - rewrite length_map, Hbl, length_firstn, length_skipn. lia.
          - rewrite length_map, Hbl. intros i Hi.
            assert (Hd : byte.unsigned dbyte = 0) by (unfold dbyte; vm_compute; reflexivity).
            pose proof (map_nth byte.unsigned (firstn 128 (skipn (128 * j) tb3)) dbyte i) as E. rewrite Hd in E. rewrite E.
            rewrite !nth_firstn. destruct (Nat.ltb_spec i 128); [|lia]. rewrite !nth_skipn.
            apply Hmap3. lia. }
        assert (Hfold : foldc (foldc Sha512.H0 (mz bytes) (nfull (mz bytes))) (Tail (mz bytes)) (S j) = Sha512.compress (foldc (foldc Sha512.H0 (mz bytes) (nfull (mz bytes))) (Tail (mz bytes)) j) (map byte.unsigned (firstn 128 (skipn (128 * j) tb3)))).
        { rewrite Hblk. apply foldc_step. exact Kf. }
        seprewrite_in (bytes_chunk tmp tb3 (128 * j) 128 Kw) Hm.
        assert (EW : (tmp + Zmod.slu (bits.of_Z 32 (Z.of_nat j)) 7)%Zmod = Zmod.add tmp (bits.of_Z 32 (Z.of_nat (128 * j)))).
        { rewrite Nat2Z.inj_mul. apply Zmod.unsigned_inj.
          rewrite !Zmod.unsigned_add, Zmod.unsigned_slu, !bits.unsigned_of_Z.
          rewrite Z.shiftl_mul_pow2 by lia. change (Z.of_nat 128) with 128 in *.
          rewrite (Z.mod_small (Z.of_nat j)) by lia.
          rewrite (Z.mod_small (128 * Z.of_nat j)) by lia.
          rewrite (Z.mod_small (Z.of_nat j * 2 ^ 7)) by lia.
          f_equal. lia. }
        repeat straightline.
        subst args. change (Zmod.unsigned 7 mod 2 ^ Z.log2 32) with 7 in *.
        rewrite EW in *.
        straightline_call.
        { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
          - ecancel_assumption.
          - assumption.
          - exact Hbl.
          - assumption.
          - assumption.
          - assumption.
          - assumption. }
        intros (-> & -> & (kk & Hk) & hs2 & ws2 & ss2 & Hm' & Hl1'' & Hl2'' & Hl3'' & Hv').
        repeat straightline.
        split.
        { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
        split; [reflexivity|].
        split.
        { repeat (match goal with x := map.put _ "t" _ |- _ => subst x end).
          repeat (match goal with x := (_ + _)%Zmod |- _ => subst x end).
          rewrite map.put_put_same. rewrite of_nat_S. reflexivity. }
        exists hs2, ws2, ss2. split; [|repeat split; try assumption].
        { coqutil.Map.SeparationLogic.seprewrite (bytes_chunk tmp tb3 (128 * j) 128 Kw).
          ecancel_assumption. }
        rewrite Hv', Hv, Hfold. reflexivity. }
      2: { rewrite <-Enb. reflexivity. }
      cbv [Morphisms.pointwise_relation Basics.impl].
      intros kq3 tq3 mq3 lq3 ((kx3 & Hk3') & -> & -> & (hs3 & ws3 & ss3 & Hmx3 & Hl31 & Hl32 & Hl33 & Hv3)).
      assert (T3 : Tr kq3 k) by (unfold Tr; repeat (match goal with x := _ : list leakage_event |- _ => subst x end); rewrite Hk3', Hkk2; close_trace).
      repeat straightline.
      eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
        refine (while_counter functions _ _ 8
          (fun j m' => exists ob', (array ptsto (bits.of_Z 32 1) msg bytes ⋆ (array ptsto (bits.of_Z 32 1) out ob' ⋆ (parr wp ws3 ⋆ (parr sp ss3 ⋆ (parr kp ks ⋆ (parr hp hs3 ⋆ (array ptsto (bits.of_Z 32 1) tmp tb3 ⋆ R)))))))%sep m' /\
             List.length ob' = 64%nat /\
             List.map byte.unsigned (firstn (8 * j) ob') = flat_map (fun w => be_bytes w 8) (firstn j (vals hs3)))
          ltac:(cbn; lia) ?[Hstep4] _ _ _ 0%nat ltac:(lia) ?[Hinv4])].
      3: { exists ob. split; [ecancel_assumption|]. split; [assumption|]. reflexivity. }
      2: { intros j mA kA trA Hj (ob' & Hm & Hlo & Hpre).
        assert (KF : Keep ((j < 8)%nat /\ Z.of_nat j < 2 ^ 32 /\ (8 * j + 8 <= 64)%nat)) by (unfold Keep; repeat split; lia).
        repeat straightline.
        destruct KF as (Kj & Kj32 & Kj64).
        straightline_call.
        { refine (conj _ (conj _ (conj _ (conj _ _)))).
          - ecancel_assumption.
          - assumption.
          - assumption.
          - rewrite bits.unsigned_of_Z_small by lia. reflexivity.
          - assumption. }
        intros (-> & -> & (kk & Hk) & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & Hm' & Hbe).
        repeat straightline.
        split.
        { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
        split; [reflexivity|].
        split.
        { repeat (match goal with x := map.put _ "t" _ |- _ => subst x end).
          repeat (match goal with x := (_ + _)%Zmod |- _ => subst x end).
          rewrite map.put_put_same. rewrite of_nat_S. reflexivity. }
        exists (firstn (8 * j) ob' ++ ([e0; e1; e2; e3] ++ ([e4; e5; e6; e7] ++ skipn (8 * j + 8) ob'))).
        split; [|split].
        - ecancel_assumption.
        - rewrite !length_app, length_firstn, length_skipn. simpl. lia.
        - assert (Hf : firstn (8 * S j) (firstn (8 * j) ob' ++ ([e0; e1; e2; e3] ++ ([e4; e5; e6; e7] ++ skipn (8 * j + 8) ob')))
                       = firstn (8 * j) ob' ++ ([e0; e1; e2; e3] ++ [e4; e5; e6; e7])).
          { replace (8 * S j)%nat with (8 * j + 8)%nat by lia.
            apply (firstn_win (firstn (8 * j) ob') [e0; e1; e2; e3] [e4; e5; e6; e7] (skipn (8 * j + 8) ob') (8 * j)); try reflexivity; rewrite length_firstn; lia. }
          rewrite Hf. rewrite map_app, Hpre.
          rewrite (firstn_snoc (vals hs3) j 0) by (rewrite vals_length; lia).
          rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r.
          rewrite vals_nth by lia.
          f_equal. exact Hbe. }
      cbv [Morphisms.pointwise_relation Basics.impl].
      intros kq4 tq4 mq4 lq4 ((kx4 & Hk4') & -> & -> & (ob4 & Hmx4 & Hlo4 & Hmap4)).
      assert (T4 : Tr kq4 k) by (unfold Tr; repeat (match goal with x := _ : list leakage_event |- _ => subst x end); rewrite Hk4'; destruct T3 as (kk3' & Hkk3); rewrite Hkk3; close_trace).
      repeat straightline.
      split.
      { exact T4. }
      exists ob4, ws3, ss3, hs3, tb3. split.
      - ecancel_assumption.
      - rewrite sha_decomp. rewrite <-Hv3.
        rewrite firstn_all2 in Hmap4 by (rewrite Hlo4; lia).
        rewrite firstn_all2 in Hmap4 by (rewrite vals_length; lia).
        exact Hmap4. }
  Qed.
End WithParameters.
