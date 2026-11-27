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

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Definition mz (bs : list Init.Byte.byte) : list Z := List.map byte.unsigned bs.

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
   
  Abort.
End WithParameters.
