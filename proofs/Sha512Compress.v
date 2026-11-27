(** Compression d'un bloc : cinq boucles sur les pas prouvés. *)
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
From AizelinSB Require Import Sha512 Sha512Bits Sha512Spec Sha512Code Sha512Mem Sha512Prims Sha512Block Sha512Steps Sha512Sched Sha512Round Sha512Fold Sha512Loop.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Definition W0 (blk : list Init.Byte.byte) : list Z := words (map byte.unsigned blk) 16.
  Definition S0 (blk : list Init.Byte.byte) : list Z := schedule (W0 blk) 64.

  Global Instance spec_of_compress : spec_of "compress" :=
    fnspec! "compress" hp bp wp sp kp / (hs : list (word * word)) (blk : list Init.Byte.byte)
        (ws ss ks : list (word * word)) R,
    { requires k tr m := m =* parr hp hs * array ptsto (bits.of_Z 32 1) bp blk * parr wp ws * parr sp ss * parr kp ks * R /\
        List.length hs = 8%nat /\ List.length blk = 128%nat /\ List.length ws = 80%nat /\
        List.length ss = 8%nat /\ List.length ks = 80%nat /\ vals ks = Sha512.K;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists hs' ws' ss', M =* parr hp hs' * array ptsto (bits.of_Z 32 1) bp blk * parr wp ws' * parr sp ss' * parr kp ks * R /\
          List.length hs' = 8%nat /\ List.length ws' = 80%nat /\ List.length ss' = 8%nat /\ vals hs' = Sha512.compress (vals hs) (map byte.unsigned blk) }.

  Lemma of_nat_S (j : nat) : (Zmod.of_Z (2 ^ 32) (Z.of_nat j) + 1)%Zmod = bits.of_Z 32 (Z.of_nat (S j)).
  Proof.
    apply Zmod.unsigned_inj. rewrite Zmod.unsigned_add, !bits.unsigned_of_Z. rewrite Nat2Z.inj_succ.
    repeat (first [rewrite Z.add_mod_idemp_l by lia | rewrite Z.add_mod_idemp_r by lia]). reflexivity.
  Qed.
  Lemma vals_setnth_same (ws : list (word * word)) j x : (j < List.length ws)%nat ->
    nth j (vals (setnth j x ws)) 0 = pr (fst x) (snd x).
  Proof. intros H. rewrite vals_nth by (rewrite setnth_length; lia). rewrite nth_setnth_same by lia. reflexivity. Qed.

  Lemma vals_setnth_other (ws : list (word * word)) i j x : (i < List.length ws)%nat -> (j < List.length ws)%nat -> i <> j ->
    nth i (vals (setnth j x ws)) 0 = nth i (vals ws) 0.
  Proof. intros. rewrite !vals_nth by (try rewrite setnth_length; lia). rewrite nth_setnth_other by lia. reflexivity. Qed.

  Lemma W0_nth (blk : list Init.Byte.byte) j : List.length blk = 128%nat -> (j < 16)%nat ->
    nth j (W0 blk) 0 = be_word (take 8 (drop (8 * j) (map byte.unsigned blk))).
  Proof. intros. unfold W0. apply words_nth; [rewrite length_map; lia|lia]. Qed.

  Lemma wnext_agree (s1 s2 : list Z) j : (16 <= j)%nat ->
    (forall i, (i < j)%nat -> nth i s1 0 = nth i s2 0) -> wnext s1 j = wnext s2 j.
  Proof.
    intros Hj H. unfold wnext. rewrite (H (j - 2)%nat) by lia. rewrite (H (j - 7)%nat) by lia.
    rewrite (H (j - 15)%nat) by lia. rewrite (H (j - 16)%nat) by lia. reflexivity.
  Qed.

  Lemma W0_length (blk : list Init.Byte.byte) : List.length blk = 128%nat -> List.length (W0 blk) = 16%nat.
  Proof. intros. unfold W0. apply words_length. rewrite length_map. lia. Qed.

  Lemma S0_spec (blk : list Init.Byte.byte) : List.length blk = 128%nat ->
    List.length (S0 blk) = 80%nat /\
    (forall i, (i < 16)%nat -> nth i (S0 blk) 0 = nth i (W0 blk) 0) /\
    (forall t, (16 <= t < 80)%nat -> nth t (S0 blk) 0 = wnext (S0 blk) t).
  Proof.
    intros H. pose proof (W0_length blk H) as HL.
    destruct (schedule_spec 64 (W0 blk) ltac:(lia)) as (A & B & C).
    unfold S0. split; [rewrite A; lia|]. split.
    - intros i Hi. apply B. lia.
    - intros t Ht. apply C. lia.
  Qed.

  Lemma list_ext_nth {A} (d : A) (l1 l2 : list A) :
    List.length l1 = List.length l2 -> (forall i, (i < List.length l1)%nat -> nth i l1 d = nth i l2 d) -> l1 = l2.
  Proof. intros. apply (nth_ext l1 l2 d d); auto. Qed.

  Lemma vals_length (ps : list (word * word)) : List.length (vals ps) = List.length ps.
  Proof. unfold vals. apply length_map. Qed.

  Lemma of_to_list (s : state) : of_list (to_list s) = s.
  Proof. destruct s as [[[[[[[a b] c] d] e] f] g] h]. reflexivity. Qed.

  Lemma to_list_of (l : list Z) : List.length l = 8%nat -> to_list (of_list l) = l.
  Proof. destruct l as [|a [|b [|c [|d [|e [|f [|g [|h [|i l]]]]]]]]]; simpl; intros; try discriminate; reflexivity. Qed.

  Lemma to_list_length (s : state) : List.length (to_list s) = 8%nat.
  Proof. destruct s as [[[[[[[a b] c] d] e] f] g] h]. reflexivity. Qed.

  Lemma compress_length (h block : list Z) : List.length h = 8%nat -> List.length (Sha512.compress h block) = 8%nat.
  Proof.
    intros H. unfold Sha512.compress. rewrite length_map, length_combine, to_list_length. lia.
  Qed.

  Lemma compress_nth (h block : list Z) i : List.length h = 8%nat -> (i < 8)%nat ->
    nth i (Sha512.compress h block) 0 =
    addw (nth i h 0) (nth i (to_list (rounds (of_list h) Sha512.K (schedule (words block 16) 64))) 0).
  Proof.
    intros H Hi. unfold Sha512.compress.
    set (s := rounds (of_list h) Sha512.K (schedule (words block 16) 64)).
    assert (Hs := to_list_length s).
    assert (E: nth i (map (fun p : Z * Z => addw (fst p) (snd p)) (combine h (to_list s))) 0 =
               (fun p : Z * Z => addw (fst p) (snd p)) (nth i (combine h (to_list s)) (0, 0)))
      by exact (map_nth (fun p : Z * Z => addw (fst p) (snd p)) (combine h (to_list s)) (0, 0) i).
    rewrite E. rewrite combine_nth by lia. reflexivity.
  Qed.

  Definition Tr (a b : list leakage_event) : Prop := exists kk, a = kk ++ b.
  Lemma Tr_trans a b c : Tr a b -> Tr b c -> Tr a c.
  Proof. intros (x & ->) (y & ->). exists (x ++ y). rewrite <-List.app_assoc. reflexivity. Qed.

  Lemma compress_ok : program_logic_goal_for_function! compress.
  Proof.
    repeat straightline.
    eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
      refine (while_counter functions _ l 16
        (fun j m' => exists ws', (array ptsto (bits.of_Z 32 1) bp blk ⋆ (parr wp ws' ⋆ (parr hp hs ⋆ parr sp ss ⋆ parr kp ks ⋆ R)))%sep m' /\
           List.length ws' = 80%nat /\ forall i, (i < j)%nat -> nth i (vals ws') 0 = nth i (W0 blk) 0)
        ltac:(cbn; lia) ?[Hstep1] k tr m 0%nat ltac:(lia) ?[Hinv1])].
    3: { (* invariant initial *)
      exists ws. split; [ecancel_assumption|]. split; [assumption|]. intros i Hi. lia. }
    2: { (* corps *)
      intros j m1 k0 tr1 Hj (ws' & Hm & Hlen & Hpre).
      repeat straightline.
      straightline_call.
      { refine (conj _ (conj _ (conj _ (conj _ _)))).
        - ecancel_assumption.
        - assumption.
        - assumption.
        - reflexivity.
        - assumption. }
      intros (-> & -> & (kk & Hk) & h & l2 & Hm' & Hpr).
      repeat straightline.
      split.
      { subst a. close_trace. }
      split; [reflexivity|].
      split.
      { subst l0 l' t. rewrite map.put_put_same. rewrite of_nat_S. reflexivity. }
      exists (setnth j (h, l2) ws'). split; [|split].
      - ecancel_assumption.
      - rewrite setnth_length; lia.
      - intros i Hi. destruct (Nat.eq_dec i j) as [->|Hne].
        + rewrite vals_setnth_same by lia. cbn [fst snd]. rewrite Hpr. rewrite W0_nth by lia. reflexivity.
        + rewrite vals_setnth_other by lia. apply Hpre. lia. }
    1: { (* après la boucle 1 *)
      cbv [Morphisms.pointwise_relation Basics.impl].
      intros k1 t1 m1 l1 ((kx1 & Hk1) & -> & -> & ws1 & Hm1 & Hlen1 & Hpre1).
      assert (T1 : Tr k1 k) by (exists kx1; exact Hk1).
      destruct (S0_spec blk H6) as (HS0len & HS0a & HS0b).
      repeat straightline.
      (* boucle 2 : échéancier *)
      eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
        refine (while_counter functions _ l 80
          (fun j m' => (16 <= j)%nat /\ exists ws', (array ptsto (bits.of_Z 32 1) bp blk ⋆ (parr wp ws' ⋆ (parr hp hs ⋆ parr sp ss ⋆ parr kp ks ⋆ R)))%sep m' /\
             List.length ws' = 80%nat /\ forall i, (i < j)%nat -> nth i (vals ws') 0 = nth i (S0 blk) 0)
          ltac:(cbn; lia) ?[Hstep2] k1 tr m1 16%nat ltac:(lia) ?[Hinv2])].
      3: { split; [lia|]. exists ws1. split; [ecancel_assumption|]. split; [assumption|]. intros i Hi. rewrite HS0a by lia. apply Hpre1. lia. }
      2: { intros j m2 k0 tr1 Hj (H16 & ws' & Hm & Hlen & Hpre).
        repeat straightline.
        straightline_call.
        { refine (conj _ (conj _ (conj _ _))).
          - ecancel_assumption.
          - assumption.
          - reflexivity.
          - lia. }
        intros (-> & -> & (kk & Hk) & h & l2 & Hm' & Hpr).
        repeat straightline.
        split.
        { subst a. close_trace. }
        split; [reflexivity|].
        split.
        { subst l0 l' t. rewrite map.put_put_same. rewrite of_nat_S. reflexivity. }
        split; [lia|]. exists (setnth j (h, l2) ws'). split; [|split].
        - ecancel_assumption.
        - rewrite setnth_length; lia.
        - intros i Hi. destruct (Nat.eq_dec i j) as [->|Hne].
          + rewrite vals_setnth_same by lia. cbn [fst snd]. rewrite Hpr.
            rewrite HS0b by lia. apply wnext_agree; [lia|]. intros i Hi'. apply Hpre. lia.
          + rewrite vals_setnth_other by lia. apply Hpre. lia. }
      cbv [Morphisms.pointwise_relation Basics.impl].
      intros k2 t2 m2 l2 ((kx2 & Hk2) & -> & -> & (H16 & ws2 & Hm2 & Hlen2 & Hpre2)).
      assert (T2 : Tr k2 k) by (eapply Tr_trans; [exists kx2; exact Hk2|exact T1]).
      assert (Hws2 : vals ws2 = S0 blk).
      { apply list_ext_nth with (d := 0); [rewrite vals_length; lia|]. intros i Hi. apply Hpre2. rewrite vals_length in Hi. lia. }
      repeat straightline.
      (* boucle 3 : copie de l'état *)
      eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
        refine (while_counter functions _ l 8
          (fun j m' => exists ss', (array ptsto (bits.of_Z 32 1) bp blk ⋆ (parr wp ws2 ⋆ (parr sp ss' ⋆ (parr hp hs ⋆ parr kp ks ⋆ R))))%sep m' /\
             List.length ss' = 8%nat /\ forall i, (i < j)%nat -> nth i ss' dz = nth i hs dz)
          ltac:(cbn; lia) ?[Hstep3] k2 tr m2 0%nat ltac:(lia) ?[Hinv3])].
      3: { exists ss. split; [ecancel_assumption|]. split; [assumption|]. intros i Hi. lia. }
      2: { intros j m3 k0 tr1 Hj (ss' & Hm & Hlen & Hpre).
        repeat straightline.
        straightline_call.
        { refine (conj _ (conj _ (conj _ (conj _ _)))).
          - ecancel_assumption.
          - assumption.
          - assumption.
          - reflexivity.
          - assumption. }
        intros (-> & -> & (kk & Hk) & Hm').
        repeat straightline.
        split.
        { subst a. close_trace. }
        split; [reflexivity|].
        split.
        { subst l0 l' t. rewrite map.put_put_same. rewrite of_nat_S. reflexivity. }
        exists (setnth j (nth j hs dz) ss'). split; [|split].
        - ecancel_assumption.
        - rewrite setnth_length; lia.
        - intros i Hi. destruct (Nat.eq_dec i j) as [->|Hne].
          + rewrite nth_setnth_same by lia. reflexivity.
          + rewrite nth_setnth_other by lia. apply Hpre. lia. }
      (* après la boucle 3 *)
      cbv [Morphisms.pointwise_relation Basics.impl].
      intros k3 t3 m3 l3 ((kx3 & Hk3) & -> & -> & (ss3 & Hm3 & Hlen3 & Hpre3)).
      assert (T3 : Tr k3 k) by (eapply Tr_trans; [exists kx3; exact Hk3|exact T2]).
      assert (Hss3 : ss3 = hs).
      { apply list_ext_nth with (d := dz); [lia|]. intros i Hi. apply Hpre3. lia. }
      subst ss3.
      assert (HlenK : List.length Sha512.K = 80%nat) by (rewrite <-H10, vals_length; assumption).
      assert (Hvh : List.length (vals hs) = 8%nat) by (rewrite vals_length; assumption).
      repeat straightline.
      (* boucle 4 : les 80 rondes *)
      eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
        refine (while_counter functions _ l 80
          (fun j m' => exists st', (array ptsto (bits.of_Z 32 1) bp blk ⋆ (parr wp ws2 ⋆ (parr sp st' ⋆ (parr hp hs ⋆ parr kp ks ⋆ R))))%sep m' /\
             List.length st' = 8%nat /\
             vals st' = to_list (rounds (of_list (vals hs)) (firstn j Sha512.K) (firstn j (S0 blk))))
          ltac:(cbn; lia) ?[Hstep4] k3 tr m3 0%nat ltac:(lia) ?[Hinv4])].
      3: { exists hs. split; [ecancel_assumption|]. split; [assumption|]. cbn [firstn rounds]. symmetry. apply to_list_of. assumption. }
      2: { intros j m4 k0 tr1 Hj (st' & Hm & Hlen & Hv).
        repeat straightline.
        straightline_call.
        { refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
          - ecancel_assumption.
          - assumption.
          - assumption.
          - assumption.
          - reflexivity.
          - assumption. }
        intros (-> & -> & (kk & Hk) & st'' & Hm' & Hlen' & Hv').
        repeat straightline.
        split.
        { subst a. close_trace. }
        split; [reflexivity|].
        split.
        { subst l0 l' t. rewrite map.put_put_same. rewrite of_nat_S. reflexivity. }
        exists st''. split; [ecancel_assumption|]. split; [assumption|].
        rewrite Hv', Hv, of_to_list, Hws2, H10.
        rewrite rounds_snoc by lia. reflexivity. }
      (* après la boucle 4 *)
      cbv [Morphisms.pointwise_relation Basics.impl].
      intros k4 t4 m4 l4 ((kx4 & Hk4) & -> & -> & (st4 & Hm4 & Hlen4 & Hv4)).
      assert (T4 : Tr k4 k) by (eapply Tr_trans; [exists kx4; exact Hk4|exact T3]).
      rewrite firstn_all2 in Hv4 by lia.
      rewrite firstn_all2 in Hv4 by (rewrite HS0len; lia).
      repeat straightline.
      (* boucle 5 : repliement *)
      eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
        refine (while_counter functions _ l 8
          (fun j m' => exists hs', (array ptsto (bits.of_Z 32 1) bp blk ⋆ (parr wp ws2 ⋆ (parr sp st4 ⋆ (parr hp hs' ⋆ parr kp ks ⋆ R))))%sep m' /\
             List.length hs' = 8%nat /\
             (forall i, (i < j)%nat -> nth i (vals hs') 0 = addw (nth i (vals hs) 0) (nth i (vals st4) 0)) /\
             (forall i, (j <= i)%nat -> (i < 8)%nat -> nth i (vals hs') 0 = nth i (vals hs) 0))
          ltac:(cbn; lia) ?[Hstep5] k4 tr m4 0%nat ltac:(lia) ?[Hinv5])].
      3: { exists hs. split; [ecancel_assumption|]. split; [assumption|]. split; [intros; lia|]. intros; reflexivity. }
      2: { intros j m5 k0 tr1 Hj (hs' & Hm & Hlen & Hlo & Hhi).
        repeat straightline.
        straightline_call.
        { refine (conj _ (conj _ (conj _ (conj _ _)))).
          - ecancel_assumption.
          - assumption.
          - assumption.
          - reflexivity.
          - assumption. }
        intros (-> & -> & (kk & Hk) & h & l' & Hm' & Hpr).
        repeat straightline.
        split.
        { subst a. close_trace. }
        split; [reflexivity|].
        split.
        { subst l0 l'0 t. rewrite map.put_put_same. rewrite of_nat_S. reflexivity. }
        exists (setnth j (h, l') hs'). split; [|split; [|split]].
        - ecancel_assumption.
        - rewrite setnth_length; lia.
        - intros i Hi. destruct (Nat.eq_dec i j) as [->|Hne].
          + rewrite vals_setnth_same by lia. cbn [fst snd]. rewrite Hpr. rewrite (Hhi j) by lia. reflexivity.
          + rewrite vals_setnth_other by lia. apply Hlo. lia.
        - intros i Hi1 Hi2. rewrite vals_setnth_other by lia. apply Hhi; lia. }
      (* fin *)
      cbv [Morphisms.pointwise_relation Basics.impl].
      intros k5 t5 m5 l5 ((kx5 & Hk5) & -> & -> & (hs5 & Hm5 & Hlen5 & Hlo5 & _)).
      assert (T5 : Tr k5 k) by (eapply Tr_trans; [exists kx5; exact Hk5|exact T4]).
      repeat straightline.
      split.
      { exact T5. }
      exists hs5, ws2, st4. split; [|split; [|split; [|split]]].
      - ecancel_assumption.
      - exact Hlen5.
      - exact Hlen2.
      - exact Hlen4.
      - assert (Hlh : List.length (vals hs) = 8%nat) by (rewrite vals_length; assumption).
        apply list_ext_nth with (d := 0).
        + rewrite vals_length, Hlen5. symmetry. apply compress_length. exact Hlh.
        + intros i Hi. rewrite vals_length, Hlen5 in Hi.
          rewrite compress_nth by assumption.
          rewrite Hlo5 by lia. rewrite Hv4. reflexivity. }
  Qed.
End WithParameters.
