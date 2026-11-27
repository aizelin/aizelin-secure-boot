(** Écriture grand-boutiste, octet du bloc final, copie du condensat. *)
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
From AizelinSB Require Import Sha512 Sha512Bits Sha512Spec Sha512Pad Sha512Code Sha512Mem Sha512Prims Sha512Block Sha512Steps Sha512Sched Sha512Round Sha512Fold.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Lemma be_bytes4 x : 0 <= x -> be_bytes x 4 = [x / 2^24 mod 256; x / 2^16 mod 256; x / 2^8 mod 256; x mod 256].
Proof. intros. cbn [be_bytes]. rewrite !Z.div_div by lia. reflexivity. Qed.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Global Instance spec_of_put_be32 : spec_of "put_be32" :=
    fnspec! "put_be32" p v / (b0 b1 b2 b3 : Init.Byte.byte) R,
    { requires k tr m := m =* array ptsto (bits.of_Z 32 1) p [b0; b1; b2; b3] * R;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists c0 c1 c2 c3, M =* array ptsto (bits.of_Z 32 1) p [c0; c1; c2; c3] * R /\
          List.map byte.unsigned [c0; c1; c2; c3] = be_bytes (Zmod.unsigned v) 4 }.

  Lemma put_be32_ok : program_logic_goal_for_function! put_be32.
  Proof.
    repeat straightline.
    seprewrite_in (array_cons (mem := mem) ptsto (bits.of_Z 32 1)) H.
    seprewrite_in (array_cons (mem := mem) ptsto (bits.of_Z 32 1)) H.
    seprewrite_in (array_cons (mem := mem) ptsto (bits.of_Z 32 1)) H.
    seprewrite_in (array_cons (mem := mem) ptsto (bits.of_Z 32 1)) H.
    seprewrite_in (array_nil (mem := mem) ptsto (bits.of_Z 32 1)) H.
    assert (E2: (p + bits.of_Z 32 1 + bits.of_Z 32 1)%Zmod = (p + bits.of_Z 32 2)%Zmod) by ring.
    assert (E3: (p + bits.of_Z 32 2 + bits.of_Z 32 1)%Zmod = (p + bits.of_Z 32 3)%Zmod) by ring.
    rewrite E2 in H. rewrite E3 in H.
    repeat straightline.
    split.
    { subst a a0 a1. close_trace. }
    exists (byte.of_Z (Zmod.unsigned v0)), (byte.of_Z (Zmod.unsigned v1)), (byte.of_Z (Zmod.unsigned v2)), (byte.of_Z (Zmod.unsigned v)).
    split.
    - coqutil.Map.SeparationLogic.seprewrite (array_cons (mem := mem) ptsto (bits.of_Z 32 1)).
      coqutil.Map.SeparationLogic.seprewrite (array_cons (mem := mem) ptsto (bits.of_Z 32 1)).
      coqutil.Map.SeparationLogic.seprewrite (array_cons (mem := mem) ptsto (bits.of_Z 32 1)).
      coqutil.Map.SeparationLogic.seprewrite (array_cons (mem := mem) ptsto (bits.of_Z 32 1)).
      coqutil.Map.SeparationLogic.seprewrite (array_nil (mem := mem) ptsto (bits.of_Z 32 1)).
      rewrite E2, E3. subst a a0 a1. ecancel_assumption.
    - subst v0 v1 v2.
      change (Zmod.unsigned 24 mod 2 ^ Z.log2 32) with 24.
      change (Zmod.unsigned 16 mod 2 ^ Z.log2 32) with 16.
      change (Zmod.unsigned 8 mod 2 ^ Z.log2 32) with 8.
      pose proof (uns_range v) as Rv.
      rewrite be_bytes4 by lia. cbn [List.map].
      rewrite !byte.unsigned_of_Z. cbv [byte.wrap]. rewrite !Zmod.unsigned_sru by lia.
      rewrite !Z.shiftr_div_pow2 by lia. reflexivity.
  Qed.

  Definition Bnd (j : nat) : Prop := (j < 256)%nat.
  Definition dbyte : Init.Byte.byte := byte.of_Z 0.

  Definition bframe (a : word) (bs : list Init.Byte.byte) (j : nat) : mem -> Prop :=
    sep (array ptsto (bits.of_Z 32 1) a (firstn j bs))
        (array ptsto (bits.of_Z 32 1) (Zmod.add (Zmod.add a (bits.of_Z 32 (Z.of_nat j))) (bits.of_Z 32 1)) (skipn (S j) bs)).

  Lemma bget (a : word) (bs : list Init.Byte.byte) (j : nat) : (j < List.length bs)%nat ->
    Lift1Prop.iff1 (array ptsto (bits.of_Z 32 1) a bs) (sep (ptsto (Zmod.add a (bits.of_Z 32 (Z.of_nat j))) (nth j bs dbyte)) (bframe a bs j)).
  Proof.
    intros H. unfold bframe.
    pose proof (array_index_nat_inbounds (default := dbyte) ptsto (bits.of_Z 32 1) bs a j H) as E.
    assert (Hu: Zmod.unsigned (bits.of_Z 32 1) = 1) by (apply bits.unsigned_of_Z_small; lia).
    rewrite Hu, Z.mul_1_l in E. rewrite E. rewrite hd_skipn_nth. cancel.
  Qed.

  Lemma bset (a : word) (bs : list Init.Byte.byte) (j : nat) (x : Init.Byte.byte) : (j < List.length bs)%nat ->
    Lift1Prop.iff1 (array ptsto (bits.of_Z 32 1) a (setnth j x bs)) (sep (ptsto (Zmod.add a (bits.of_Z 32 (Z.of_nat j))) x) (bframe a bs j)).
  Proof.
    intros H. unfold bframe, setnth.
    rewrite (array_append ptsto (bits.of_Z 32 1) (firstn j bs) (x :: skipn (S j) bs) a).
    rewrite array_cons. rewrite length_firstn, Nat.min_l by lia.
    assert (Hu: Zmod.unsigned (bits.of_Z 32 1) = 1) by (apply bits.unsigned_of_Z_small; lia).
    rewrite Hu, Z.mul_1_l. cancel.
  Qed.

  Definition pbyte (j rr : nat) (sb : list Init.Byte.byte) : Init.Byte.byte :=
    if (j <? rr)%nat then nth j sb dbyte else if (j =? rr)%nat then byte.of_Z 128 else byte.of_Z 0.

  Global Instance spec_of_pad_step : spec_of "pad_step" :=
    fnspec! "pad_step" tmp src t r / (tb sb : list Init.Byte.byte) (j rr : nat) R,
    { requires k tr m := m =* array ptsto (bits.of_Z 32 1) tmp tb * array ptsto (bits.of_Z 32 1) src sb * R /\
        (j < List.length tb)%nat /\ List.length sb = rr /\ Zmod.unsigned t = Z.of_nat j /\ Zmod.unsigned r = Z.of_nat rr /\ (rr < 128)%nat;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        M =* array ptsto (bits.of_Z 32 1) tmp (setnth j (pbyte j rr sb) tb) * array ptsto (bits.of_Z 32 1) src sb * R }.

  Lemma pad_step_ok : program_logic_goal_for_function! pad_step.
  Proof.
    repeat straightline.
    assert (Hrt: forall b : Init.Byte.byte, byte.of_Z (Zmod.unsigned (bits.of_Z 32 (byte.unsigned b))) = b).
    { intros b. pose proof (byte.unsigned_range b). rewrite bits.unsigned_of_Z_small by lia. apply byte.of_Z_unsigned. }
    assert (Hz: forall x, 0 <= x < 256 -> byte.of_Z (Zmod.unsigned (bits.of_Z 32 x)) = byte.of_Z x).
    { intros x Hx. rewrite bits.unsigned_of_Z_small by lia. reflexivity. }
    assert (Ht : Zmod.unsigned t = Z.of_nat j) by assumption.
    assert (Hr : Zmod.unsigned r = Z.of_nat rr) by assumption.
    assert (Et : t = bits.of_Z 32 (Z.of_nat j)) by (rewrite <-(Zmod.of_Z_unsigned t), Ht; reflexivity).
    assert (Er : r = bits.of_Z 32 (Z.of_nat rr)) by (rewrite <-(Zmod.of_Z_unsigned r), Hr; reflexivity).
    hnf. eexists. eexists. split; [repeat straightline|].
    split; intros Hv.
    - rewrite Ht, Hr in Hv.
      destruct (Z.ltb_spec (Z.of_nat j) (Z.of_nat rr)) as [Hj|Hj]; [|exfalso; apply Hv; cbn; apply Zmod.unsigned_0].
      assert (Hjr : (j < rr)%nat) by lia.
      subst t r. seprewrite_in (bget src sb j ltac:(lia)) H.
      seprewrite_in (bget tmp tb j ltac:(lia)) H.
      repeat straightline.
      split. { close_trace. }
      unfold pbyte. destruct (Nat.ltb_spec j rr); [|lia].
      subst v. rewrite Hrt in H5.
      coqutil.Map.SeparationLogic.seprewrite (bset tmp tb j (nth j sb dbyte) ltac:(lia)).
      coqutil.Map.SeparationLogic.seprewrite (bget src sb j ltac:(lia)).
      ecancel_assumption.
    - rewrite Ht, Hr in Hv.
      revert Hv. destruct (Z.ltb_spec (Z.of_nat j) (Z.of_nat rr)) as [Hj|Hj]; intros Hv.
      { exfalso. vm_compute in Hv. discriminate Hv. }
      hnf. eexists. eexists. split; [repeat straightline|].
      split; intros Hv2.
      + revert Hv2. destruct (Zmod.eqb_spec t r) as [Heq|Hne]; intros Hv2.
        * assert (Hjr : j = rr) by (pose proof (f_equal Zmod.unsigned Heq); lia). subst rr. subst t r.
          seprewrite_in (bget tmp tb j ltac:(lia)) H.
          repeat straightline.
          split. { close_trace. }
          unfold pbyte. destruct (Nat.ltb_spec j (List.length sb)); [lia|]. destruct (Nat.eqb_spec j (List.length sb)); [|lia].
          subst v. match goal with Hm : context [byte.of_Z (Zmod.unsigned (Zmod.of_Z _ _))] |- _ => rewrite Hz in Hm by lia end.
          coqutil.Map.SeparationLogic.seprewrite (bset tmp tb j (byte.of_Z 128) ltac:(lia)).
          ecancel_assumption.
        * exfalso. apply Hv2. vm_compute. reflexivity.
      + revert Hv2. destruct (Zmod.eqb_spec t r) as [Heq|Hne]; intros Hv2.
        * exfalso. vm_compute in Hv2. discriminate Hv2.
        * assert (Hjr : j <> rr) by (intro; apply Hne; apply Zmod.unsigned_inj; lia).
          subst t r.
          seprewrite_in (bget tmp tb j ltac:(lia)) H.
          repeat straightline.
          split. { close_trace. }
          unfold pbyte. destruct (Nat.ltb_spec j rr); [lia|]. destruct (Nat.eqb_spec j rr); [lia|].
          subst v. match goal with Hm : context [byte.of_Z (Zmod.unsigned (Zmod.of_Z _ _))] |- _ => rewrite Hz in Hm by lia end.
          coqutil.Map.SeparationLogic.seprewrite (bset tmp tb j (byte.of_Z 0) ltac:(lia)).
          ecancel_assumption.
  Qed.

  Lemma bytes_join (a : word) (P C1 C2 S : list Init.Byte.byte) :
    List.length C1 = 4%nat -> List.length C2 = 4%nat ->
    Lift1Prop.iff1 (array ptsto (bits.of_Z 32 1) a (P ++ (C1 ++ (C2 ++ S))))
      (sep (array ptsto (bits.of_Z 32 1) (Zmod.add a (bits.of_Z 32 (Z.of_nat (List.length P)))) C1)
      (sep (array ptsto (bits.of_Z 32 1) (Zmod.add a (bits.of_Z 32 (Z.of_nat (List.length P) + 4))) C2)
      (sep (array ptsto (bits.of_Z 32 1) a P)
           (array ptsto (bits.of_Z 32 1) (Zmod.add a (bits.of_Z 32 (Z.of_nat (List.length P) + 8))) S)))).
  Proof.
    intros H1 H2.
    assert (Hu: Zmod.unsigned (bits.of_Z 32 1) = 1) by (apply bits.unsigned_of_Z_small; lia).
    rewrite !array_append. rewrite H1, H2, Hu. rewrite !Z.mul_1_l. rewrite !addr_add.
    replace (Z.of_nat (List.length P) + Z.of_nat 4 + Z.of_nat 4) with (Z.of_nat (List.length P) + 8) by (simpl; lia).
    replace (Z.of_nat (List.length P) + Z.of_nat 4) with (Z.of_nat (List.length P) + 4) by (simpl; lia).
    cancel.
  Qed.

  Global Instance spec_of_copy_out : spec_of "copy_out" :=
    fnspec! "copy_out" out hp t / (ob : list Init.Byte.byte) (hs : list (word * word)) (j : nat) R,
    { requires k tr m := m =* array ptsto (bits.of_Z 32 1) out ob * parr hp hs * R /\
        List.length ob = 64%nat /\ List.length hs = 8%nat /\ Zmod.unsigned t = Z.of_nat j /\ (j < 8)%nat;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists c0 c1 c2 c3 c4 c5 c6 c7, M =* array ptsto (bits.of_Z 32 1) out
            (firstn (8 * j) ob ++ ([c0; c1; c2; c3] ++ ([c4; c5; c6; c7] ++ skipn (8 * j + 8) ob))) * parr hp hs * R /\
          List.map byte.unsigned [c0; c1; c2; c3; c4; c5; c6; c7] = be_bytes (pr (fst (nth j hs dz)) (snd (nth j hs dz))) 8 }.

  Lemma copy_out_ok : program_logic_goal_for_function! copy_out.
  Proof.
    repeat straightline.
    assert (Ht : Zmod.unsigned t = Z.of_nat j) by assumption.
    assert (Et : t = bits.of_Z 32 (Z.of_nat j)) by (rewrite <-(Zmod.of_Z_unsigned t), Ht; reflexivity).
    subst t.
    eassert (Hh: (parr hp hs * _)%sep m) by ecancel_assumption.
    pose proof (parr_scalars m hp hs _ j dz Hh ltac:(lia)) as XH. clear Hh.
    assert (EH: pa hp j = (hp + bits.of_Z 32 (Z.of_nat j) * 8)%Zmod) by (unfold pa; ZnWords).
    assert (E4: Zmod.add (pa hp j) (bits.of_Z 32 4) = (hp + bits.of_Z 32 (Z.of_nat j) * 8 + 4)%Zmod) by (rewrite EH; ring).
    rewrite E4, EH in XH.
    pose proof (bytes_chunk2 out ob (8 * j) ltac:(lia)) as Hc.
    match goal with Hm : (array ptsto _ out _ ⋆ _)%sep m |- _ => seprewrite_in Hc Hm end.
    destruct (list4 (firstn 4 (skipn (8 * j) ob)) ltac:(rewrite length_firstn, length_skipn; lia)) as (b0 & b1 & b2 & b3 & E1).
    destruct (list4 (firstn 4 (skipn (8 * j + 4) ob)) ltac:(rewrite length_firstn, length_skipn; lia)) as (b4 & b5 & b6 & b7 & E2).
    rewrite E1, E2 in *.
    assert (EA: (out + bits.of_Z 32 (Z.of_nat j) * 8)%Zmod = Zmod.add out (bits.of_Z 32 (Z.of_nat (8 * j)))) by (rewrite Nat2Z.inj_mul; ZnWords).
    assert (EB: (out + bits.of_Z 32 (Z.of_nat j) * 8 + 4)%Zmod = Zmod.add out (bits.of_Z 32 (Z.of_nat (8 * j) + 4))) by (rewrite Nat2Z.inj_mul; ZnWords).
    rewrite <-EA, <-EB in *.
    repeat straightline.
    straightline_call. { ecancel_assumption. }
    intros (-> & -> & (kk1 & Hk1) & c0 & c1 & c2 & c3 & Hm1 & Hb1). repeat straightline.
    straightline_call. { ecancel_assumption. }
    intros (-> & -> & (kk2 & Hk2) & c4 & c5 & c6 & c7 & Hm2 & Hb2). repeat straightline.
    split.
    { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
    exists c0, c1, c2, c3, c4, c5, c6, c7. split.
    - coqutil.Map.SeparationLogic.seprewrite (bytes_join out (firstn (8 * j) ob) [c0; c1; c2; c3] [c4; c5; c6; c7] (skipn (8 * j + 8) ob) eq_refl eq_refl).
      rewrite length_firstn, Nat.min_l by lia.
      rewrite <-EA, <-EB. ecancel_assumption.
    - pose proof (uns_range (fst (nth j hs dz))) as R1. pose proof (uns_range (snd (nth j hs dz))) as R2.
      unfold pr. rewrite be_bytes_pair by lia.
      cbn [List.map] in *. subst v l. rewrite <-Hb1, <-Hb2. reflexivity.
  Qed.

  (** Fenêtre de [n] octets à l'offset [k]. *)
  Lemma bytes_chunk (a : word) (bs : list Init.Byte.byte) (k n : nat) : (k + n <= List.length bs)%nat ->
    Lift1Prop.iff1 (array ptsto (bits.of_Z 32 1) a bs)
      (sep (array ptsto (bits.of_Z 32 1) (Zmod.add a (bits.of_Z 32 (Z.of_nat k))) (firstn n (skipn k bs)))
      (sep (array ptsto (bits.of_Z 32 1) a (firstn k bs))
           (array ptsto (bits.of_Z 32 1) (Zmod.add a (bits.of_Z 32 (Z.of_nat k + Z.of_nat n))) (skipn (k + n) bs)))).
  Proof.
    intros H.
    assert (E: bs = firstn k bs ++ (firstn n (skipn k bs) ++ skipn (k + n) bs)).
    { replace (k + n)%nat with (n + k)%nat by lia. rewrite <-skipn_skipn. rewrite firstn_skipn. rewrite firstn_skipn. reflexivity. }
    assert (Lk: List.length (firstn k bs) = k) by (rewrite length_firstn; lia).
    assert (L1: List.length (firstn n (skipn k bs)) = n) by (rewrite length_firstn, length_skipn; lia).
    assert (Hu: Zmod.unsigned (bits.of_Z 32 1) = 1) by (apply bits.unsigned_of_Z_small; lia).
    pattern bs at 1. rewrite E.
    rewrite !array_append. rewrite Lk, L1, Hu. rewrite !Z.mul_1_l. rewrite !addr_add.
    cancel.
  Qed.

  Lemma bytes_split (a : word) (bs : list Init.Byte.byte) (k : nat) : (k <= List.length bs)%nat ->
    Lift1Prop.iff1 (array ptsto (bits.of_Z 32 1) a bs)
      (sep (array ptsto (bits.of_Z 32 1) a (firstn k bs))
           (array ptsto (bits.of_Z 32 1) (Zmod.add a (bits.of_Z 32 (Z.of_nat k))) (skipn k bs))).
  Proof.
    intros H.
    assert (Hu: Zmod.unsigned (bits.of_Z 32 1) = 1) by (apply bits.unsigned_of_Z_small; lia).
    pattern bs at 1. rewrite <-(firstn_skipn k bs).
    rewrite array_append. rewrite length_firstn, Nat.min_l by lia. rewrite Hu, Z.mul_1_l. cancel.
  Qed.
End WithParameters.
