(** Jalon 4 : multiplication scalaire [ge_smul] (code de [src/verify/Ed25519Code.v]) : R = [k]P exactement comme [Ed25519.pmul]. *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519 Ed25519Code.
From AizelinSBProofs Require Import Ed25519Point.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep25519.
Local Existing Instance frep25519_ok.

Local Notation F := (Zmod Specs.Field.M).
Local Notation FE := (Compilation2.FElem (Some tight_bounds)).

Definition smul_step_model (Dc : F) (st b : bool) (R P : \<< F, F, F, F \>>) (K : F) : \<< F, F, F, F \>> :=
  let R1 := if st then (let '\<X, Y, Z, T\> := R in ge_dbl_gallina Dc X Y Z T) else R in
  if b then (if st then (let '\<X, Y, Z, T\> := R1 in let '\<PX, PY, PZ, _\> := P in ge_add_gallina X Y Z T PX PY PZ K) else P)
  else R1.

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).

  Instance spec_of_ge_smul_step : spec_of "ge_smul_step" :=
    fnspec! "ge_smul_step" (pR pP pD pk i st : bits 32) / (Dc RX RY RZ RT PX PY PZ PT PK : F) (kb : list byte) R ~> st',
    { requires tr mem :=
        (FE pD Dc * FE pR RX * FE (pR .+ 40) RY * FE (pR .+ 80) RZ * FE (pR .+ 120) RT
         * FE pP PX * FE (pP .+ 40) PY * FE (pP .+ 80) PZ * FE (pP .+ 120) PT * FE (pP .+ 160) PK
         * array ptsto (bits.of_Z 32 1) pk kb * R)%sep mem /\
        Zmod.unsigned i < 8 * Z.of_nat (length kb) /\ (Zmod.unsigned st = 0 \/ Zmod.unsigned st = 1);
      ensures tr' mem' := tr' = tr /\
        let b := Z.testbit (le_combine kb) (Zmod.unsigned i) in
        Zmod.unsigned st' = (if Zmod.unsigned st =? 1 then 1 else Z.b2z b) /\
        exists RX' RY' RZ' RT' : F,
          smul_step_model Dc (Zmod.unsigned st =? 1) b \<RX, RY, RZ, RT\> \<PX, PY, PZ, PT\> PK = \<RX', RY', RZ', RT'\> /\
          (FE pD Dc * FE pR RX' * FE (pR .+ 40) RY' * FE (pR .+ 80) RZ' * FE (pR .+ 120) RT'
           * FE pP PX * FE (pP .+ 40) PY * FE (pP .+ 80) PZ * FE (pP .+ 120) PT * FE (pP .+ 160) PK
           * array ptsto (bits.of_Z 32 1) pk kb * R)%sep mem' }.

  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.

  Lemma cmd_weaken call c t m l (P Q : Semantics.trace -> map.rep -> map.rep -> Prop) :
    WeakestPrecondition.cmd call c t m l P -> (forall t m l, P t m l -> Q t m l) -> WeakestPrecondition.cmd call c t m l Q.
  Proof. intros H HPQ. eapply WeakestPreconditionProperties.Proper_cmd; [ | exact H]. intros ? ? ? Hp; exact (HPQ _ _ _ Hp). Qed.

  Ltac unlet := repeat match goal with x := _ |- _ => subst x end.

  Ltac call_with H :=
    eapply WeakestPreconditionProperties.Proper_call; cycle -1;
      [ eapply H | .. ]; [ .. | intros ? ? ? ?].

  (** Le bit [i] de l'entier petit-boutiste [kb] (preuve reprise de [compile_sctestbit] de fiat-crypto). *)
  Lemma testbit_dexpr mem (l : map.rep) (pk i : bits 32) kb Rk :
    map.get l "pk" = Some pk -> map.get l "i" = Some i ->
    (array ptsto (bits.of_Z 32 1) pk kb * Rk)%sep mem ->
    Zmod.unsigned i < 8 * Z.of_nat (length kb) ->
    WeakestPrecondition.dexpr mem l
      (expr.op bopname.and (expr.op bopname.sru (expr.load access_size.one
         (expr.op bopname.add (expr.var "pk") (expr.op bopname.sru (expr.var "i") (expr.literal 3))))
         (expr.op bopname.and (expr.var "i") (expr.literal 7))) (expr.literal 1))
      (word.b2w (Z.testbit (le_combine kb) (Zmod.unsigned i))).
  Proof.
    intros Hpk Hi H Hlen.
    repeat straightline.
    repeat (eexists; split; repeat straightline'; eauto); cbn [Semantics.interp_binop Semantics.slu Semantics.sru Semantics.srs Semantics.ltu Semantics.lts].
    eapply load_one_of_sep.
    unshelve (
    let Hrw := open_constr:(@bytearray_index_inbounds _ _ _ _ _ _ _ _ : Lift1Prop.iff1 _ _) in
    seprewrite0_in Hrw H; ecancel_assumption).
    all : cycle 1.
    all: try eapply Zmod.unsigned_inj.
    all: unfold word.b2w.
    all: subst_lets_in_goal; subst.
    all : repeat rewrite ?word.unsigned_b2w, ?bits.unsigned_of_Z, ?bits.unsigned_and, ?Zmod.unsigned_sru.
    all : rewrite ?Z.mod_small.
    all : change 7 with (Z.ones 3); change 1 with (Z.ones 1); rewrite ?Z.land_ones.
    all : rewrite ?Z.shiftr_div_pow2; change (2^3) with 8; change (2^1) with 2.
    all : rewrite <-?hd_skipn_nth_default.
    1: rewrite <-Z.testbit_spec'; f_equal.
    1: setoid_rewrite Z2Nat.inj_div.
    all : try match goal with |- 0 <= byte.unsigned ?x < _ => epose proof byte.unsigned_range x end.
    all : try (cbn in *; Lia.lia).
    all : try (rewrite (Z.mod_small (Z.ones 3)) by (cbn; Lia.lia);
               rewrite Z.land_ones by Lia.lia;
               match goal with |- 0 <= ?a mod 2 ^ 3 < _ => pose proof Z.mod_pos_bound a (2 ^ 3) ltac:(Lia.lia) end;
               cbn; Lia.lia).
    all : try (case Z.testbit; cbn; Lia.lia).
    rewrite <-(LittleEndianList.split_le_combine kb) at 2.
    2: apply (bits.unsigned_range i); lia.
    pose proof (bits.unsigned_range i ltac:(lia)) as Hr. pose proof (Z.mod_pos_bound (Zmod.unsigned i) 8 ltac:(lia)) as Hm.
    rewrite LittleEndianList.nth_default_le_split
      by (apply Nat.Div0.div_lt_upper_bound; change (Z.to_nat 8) with 8%nat; lia).
    rewrite byte.unsigned_of_Z. cbv [byte.wrap].
    rewrite <- Z.land_ones by lia. rewrite Z.land_spec, Z.ones_spec_low by lia. rewrite Bool.andb_true_r.
    rewrite Z.shiftr_spec by lia. f_equal.
    rewrite Nat2Z.inj_div, Z2Nat.id by lia. change (Z.of_nat (Z.to_nat 8)) with 8.
    pose proof (Z.div_mod (Zmod.unsigned i) 8 ltac:(lia)). lia.
  Qed.

  Lemma ge_smul_step_ok functions :
    map.get functions "ge_smul_step" = Some ge_smul_step ->
    spec_of_ge_dbl functions -> spec_of_ge_add functions -> spec_of_ge_copy functions ->
    spec_of_ge_smul_step functions.
  Proof.
    intros Hf Hdbl Hadd Hcp.
    repeat intro. eapply start_func; [exact Hf|]. cbv match beta delta [WeakestPrecondition.func ge_smul_step].
    repeat straightline.
    exists (word.b2w (Z.testbit (le_combine kb) (Zmod.unsigned i))). split.
    { eapply testbit_dexpr; [reflexivity|reflexivity|ecancel_assumption|assumption]. }
    repeat straightline.
    destruct (Z.testbit (le_combine kb) (Zmod.unsigned i)) eqn:Etb.
    all: destruct H1 as [Hst|Hst].
    (* st = 0, b = 1 : copie *)
    1: { eapply cmd_weaken with (P := fun t' m' l' => t' = tr /\ l' = l0 /\ (FE pD Dc * FE pR RX * FE (pR .+ 40) RY * FE (pR .+ 80) RZ * FE (pR .+ 120) RT
           * FE pP PX * FE (pP .+ 40) PY * FE (pP .+ 80) PZ * FE (pP .+ 120) PT * FE (pP .+ 160) PK
           * array ptsto (bits.of_Z 32 1) pk kb * R)%sep m').
      { split_if ltac:(repeat straightline).
        - intros Hnz. exfalso. apply Hnz. exact Hst.
        - intros _. repeat straightline. auto. }
      intros t' m' l' (-> & -> & Hm).
      split_if ltac:(repeat straightline).
      2: { intros Hb. exfalso. unlet. rewrite word.unsigned_b2w in Hb. cbn in Hb. discriminate. }
      intros _. split_if ltac:(repeat straightline).
      { intros Hnz. exfalso. apply Hnz. exact Hst. }
      intros _. repeat straightline.
      call_with Hcp. { ecancel_assumption. }
      repeat straightline.
      split.
      { subst_lets_in_goal. rewrite Hst. reflexivity. }
      eexists _, _, _, _; split; cycle 1; [ecancel_assumption|].
      cbv [smul_step_model]. rewrite Hst. cbn -[ge_copy_gallina].
      etransitivity; [|eassumption]; reflexivity. }
    (* st = 1, b = 1 : doublement puis addition *)
    1: { eapply cmd_weaken with (P := fun t' m' l' => t' = tr /\ l' = l0 /\ exists RX1 RY1 RZ1 RT1 : F,
             ge_dbl_gallina Dc RX RY RZ RT = \<RX1, RY1, RZ1, RT1\> /\
             (FE pD Dc * FE pR RX1 * FE (pR .+ 40) RY1 * FE (pR .+ 80) RZ1 * FE (pR .+ 120) RT1
           * FE pP PX * FE (pP .+ 40) PY * FE (pP .+ 80) PZ * FE (pP .+ 120) PT * FE (pP .+ 160) PK
           * array ptsto (bits.of_Z 32 1) pk kb * R)%sep m').
      { split_if ltac:(repeat straightline).
        2: { intros Hz. exfalso. unlet. rewrite Hst in Hz. discriminate. }
        intros _. repeat straightline.
        call_with Hdbl. { ecancel_assumption. }
        repeat straightline.
        try (split; [reflexivity|]); try (split; [reflexivity|]).
        eexists _, _, _, _; split; [eassumption|ecancel_assumption]. }
      intros t' m' l' (-> & -> & RX1 & RY1 & RZ1 & RT1 & HR1 & Hm).
      split_if ltac:(repeat straightline).
      2: { intros Hb. exfalso. unlet. rewrite word.unsigned_b2w in Hb. cbn in Hb. discriminate. }
      intros _. split_if ltac:(repeat straightline).
      2: { intros Hz. exfalso. unlet. rewrite Hst in Hz. discriminate. }
      intros _. repeat straightline.
      call_with Hadd. { ecancel_assumption. }
      repeat straightline.
      split.
      { rewrite Hst. reflexivity. }
      eexists _, _, _, _; split; cycle 1; [ecancel_assumption|].
      cbv [smul_step_model]. rewrite Hst. change (1 =? 1) with true. cbv beta iota. rewrite HR1. cbv beta iota.
      etransitivity; [|eassumption]; reflexivity. }
    (* st = 0, b = 0 *)
    1: { split_if ltac:(repeat straightline).
      { intros Hnz. exfalso. apply Hnz. exact Hst. }
      intros _. repeat straightline.
      split_if ltac:(repeat straightline).
      { intros Hb. exfalso. unlet. apply Hb. rewrite word.unsigned_b2w. reflexivity. }
      intros _. repeat straightline.
      split.
      { rewrite Hst. reflexivity. }
      eexists _, _, _, _; split; cycle 1; [ecancel_assumption|].
      cbv [smul_step_model]. rewrite Hst. reflexivity. }
    (* st = 1, b = 0 : doublement *)
    1: { split_if ltac:(repeat straightline).
      2: { intros Hz. exfalso. unlet. rewrite Hst in Hz. discriminate. }
      intros _. repeat straightline.
      call_with Hdbl. { ecancel_assumption. }
      repeat straightline.
      split_if ltac:(repeat straightline).
      { intros Hb. exfalso. unlet. apply Hb. rewrite word.unsigned_b2w. reflexivity. }
      intros _. repeat straightline.
      split.
      { rewrite Hst. reflexivity. }
      eexists _, _, _, _; split; cycle 1; [ecancel_assumption|].
      cbv [smul_step_model]. rewrite Hst. change (1 =? 1) with true. cbv beta iota.
      etransitivity; [|eassumption]; reflexivity. }
  Qed.
End Proofs.

#[global] Existing Instances spec_of_ge_smul_step.
