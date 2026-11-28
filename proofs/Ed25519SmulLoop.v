(** Jalon 4 : boucle de [ge_smul] : R = [k]P (valeurs de [Ed25519.pmul]) pour l'entier [k] de 32 octets petit-boutistes. *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519 Ed25519Code.
From AizelinSBProofs Require Import Ed25519Point Ed25519PointZ Ed25519Smul.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep25519.
Local Existing Instance frep25519_ok.

Local Notation F := (Zmod Specs.Field.M).
Local Notation FE := (Compilation2.FElem (Some tight_bounds)).
Local Notation FN := (Compilation2.FElem None).
Local Notation u := Zmod.unsigned.

(** Masque la constante [d] à [lia] (qui chercherait à l'évaluer). *)
Definition is_d (x : Z) : Prop := x = d.
Definition is_cached (K T D : F) : Prop := K = ((T + T) * D)%Zmod.

Definition uPF (X Y Z T : F) : point := uP X Y Z T.

Definition uP4 (R : \<< F, F, F, F \>>) : point := let '\<X, Y, Z, T\> := R in uP X Y Z T.

(** Le modèle d'un pas, en valeurs de la spécification. *)
Lemma step_model_spec (Dc RX RY RZ RT PX PY PZ PT PK : F) st b R' :
  u Dc = d -> PK = ((PT + PT) * Dc)%Zmod ->
  smul_step_model Dc st b \<RX, RY, RZ, RT\> \<PX, PY, PZ, PT\> PK = R' ->
  uP4 R' = if st then (if b then padd (padd (uP RX RY RZ RT) (uP RX RY RZ RT)) (uP PX PY PZ PT)
                       else padd (uP RX RY RZ RT) (uP RX RY RZ RT))
           else (if b then uP PX PY PZ PT else uP RX RY RZ RT).
Proof.
  intros Hd HK <-. destruct st, b; cbv [smul_step_model]; cbv beta iota.
  - destruct (ge_dbl_gallina Dc RX RY RZ RT) as [A [B [C D]]] eqn:E1. cbv beta iota.
    destruct (ge_add_gallina A B C D PX PY PZ PK) as [X3 [Y3 [Z3 T3]]] eqn:E2. cbv [uP4]. cbv beta iota.
    rewrite (ge_add_padd Dc A B C D PX PY PZ PT PK X3 Y3 Z3 T3 Hd HK E2).
    rewrite (ge_dbl_padd Dc RX RY RZ RT A B C D Hd E1). reflexivity.
  - destruct (ge_dbl_gallina Dc RX RY RZ RT) as [A [B [C D]]] eqn:E1. cbv [uP4]. cbv beta iota.
    exact (ge_dbl_padd Dc RX RY RZ RT A B C D Hd E1).
  - reflexivity.
  - reflexivity.
Qed.

Lemma le_combine_bound (kb : list byte) : 0 <= le_combine kb < 2 ^ (8 * Z.of_nat (length kb)).
Proof. apply le_combine_bound. Qed.

Lemma sub1_unsigned (a : bits 32) : u a <> 0 -> u (Zmod.sub a (Zmod.of_Z _ 1)) = u a - 1.
Proof.
  intros H. rewrite Zmod.unsigned_sub. change (u (Zmod.of_Z (2 ^ 32) 1)) with 1.
  pose proof (bits.unsigned_range a ltac:(lia)). apply Z.mod_small. lia.
Qed.
Lemma pos_of_nz (a : bits 32) : u a <> 0 -> 0 < u a.
Proof. intros H. pose proof (bits.unsigned_range a ltac:(lia)). lia. Qed.

(** L'invariant de la boucle : préfixe n = k / 2^j des bits de poids fort, R = [n]P, drapeau st = (n > 0). *)
Lemma inv_step (k j st : Z) (b : bool) (R R' P : point) :
  0 <= k -> 0 < j -> (st = 0 \/ st = 1) -> (st = 1 <-> 0 < k / 2 ^ j) -> R = pmul (k / 2 ^ j) P ->
  b = Z.testbit k (j - 1) ->
  R' = (if st =? 1 then (if b then padd (padd R R) P else padd R R) else (if b then P else R)) ->
  let st' := if st =? 1 then 1 else Z.b2z b in
  (st' = 0 \/ st' = 1) /\ (st' = 1 <-> 0 < k / 2 ^ (j - 1)) /\ R' = pmul (k / 2 ^ (j - 1)) P.
Proof.
  intros Hk Hj Hst Hiff HR Hb HR' st'. subst st'.
  rewrite (div_step k j Hj), <- Hb.
  assert (Hn : 0 <= k / 2 ^ j) by (apply Z.div_pos; lia).
  destruct Hst as [-> | ->]; cbn [Z.eqb Pos.eqb] in *.
  - assert (E0 : k / 2 ^ j = 0) by (destruct Hiff as [_ H]; lia). rewrite E0 in *.
    destruct b; cbn [Z.b2z] in *; subst R'.
    + split; [lia|]. split; [lia|]. reflexivity.
    + split; [lia|]. split; [lia|]. rewrite HR. reflexivity.
  - assert (Hpos : 0 < k / 2 ^ j) by (apply Hiff; reflexivity).
    destruct b; cbn [Z.b2z] in *; subst R' R.
    + split; [lia|]. split; [lia|]. symmetry. apply pmul_double1. exact Hpos.
    + split; [lia|]. split; [lia|]. rewrite Z.add_0_r. symmetry. apply pmul_double. exact Hpos.
Qed.

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).

  Instance spec_of_ge_smul : spec_of "ge_smul" :=
    fnspec! "ge_smul" (pR pP pD pk : bits 32) / (Dc RX RY RZ RT PX PY PZ PT PK : F) (kb : list byte) R,
    { requires tr mem :=
        (FE pD Dc * FN pR RX * FN (pR .+ 40) RY * FN (pR .+ 80) RZ * FN (pR .+ 120) RT
         * FE pP PX * FE (pP .+ 40) PY * FE (pP .+ 80) PZ * FE (pP .+ 120) PT * FE (pP .+ 160) PK
         * array ptsto (bits.of_Z 32 1) pk kb * R)%sep mem /\
        length kb = 32%nat /\ u Dc = d /\ PK = ((PT + PT) * Dc)%Zmod;
      ensures tr' mem' := tr' = tr /\
        exists RX' RY' RZ' RT' : F,
          uP RX' RY' RZ' RT' = pmul (le_combine kb) (uP PX PY PZ PT) /\
          (FE pD Dc * FE pR RX' * FE (pR .+ 40) RY' * FE (pR .+ 80) RZ' * FE (pR .+ 120) RT'
           * FE pP PX * FE (pP .+ 40) PY * FE (pP .+ 80) PZ * FE (pP .+ 120) PT * FE (pP .+ 160) PK
           * array ptsto (bits.of_Z 32 1) pk kb * R)%sep mem' }.

  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.
  Ltac unlet := repeat match goal with x := _ |- _ => subst x end.
  Ltac call_with H :=
    eapply WeakestPreconditionProperties.Proper_call; cycle -1;
      [ eapply H | .. ]; [ .. | intros ? ? ? ?].

  Lemma ge_smul_ok functions :
    map.get functions "ge_smul" = Some ge_smul ->
    spec_of_ge_zero functions -> spec_of_ge_smul_step functions ->
    spec_of_ge_smul functions.
  Proof.
    intros Hf Hzero Hstep.
    repeat intro. eapply start_func; [exact Hf|]. cbv match beta delta [WeakestPrecondition.func ge_smul].
    repeat straightline.
    match goal with H : u Dc = d |- _ => change (is_d (u Dc)) in H end.
    call_with Hzero. { ecancel_assumption. }
    repeat straightline.
    pose proof (le_combine_bound kb) as Hkb.
    match goal with H : length kb = 32%nat |- _ => rewrite H in Hkb end.
    change (2 ^ (8 * Z.of_nat 32)) with (2 ^ 256) in Hkb.
    assert (Hk0 : 0 <= le_combine kb) by apply Hkb.
    assert (E0 : le_combine kb / 2 ^ 256 = 0) by (apply Z.div_small; exact Hkb).
    clear Hkb.
    match goal with H : ge_zero_gallina _ _ _ _ = _ |- _ => rename H into Hz0 end.
    cbv [ge_zero_gallina nlet] in Hz0. inversion Hz0; subst; clear Hz0.
    eapply Loops.wp_while.
    eexists nat, lt, (fun v t m l' => exists (iw sw : bits 32) (A B C D : F),
      v = Z.to_nat (u iw) /\ t = a /\ l' = map.put (map.put l "st" sw) "i" iw /\ u iw <= 256 /\
      (u sw = 0 \/ u sw = 1) /\ (u sw = 1 <-> 0 < le_combine kb / 2 ^ u iw) /\
      uPF A B C D = pmul (le_combine kb / 2 ^ u iw) (uPF PX PY PZ PT) /\
      (FE pD Dc * FE pR A * FE (pR .+ 40) B * FE (pR .+ 80) C * FE (pR .+ 120) D
       * FE pP PX * FE (pP .+ 40) PY * FE (pP .+ 80) PZ * FE (pP .+ 120) PT * FE (pP .+ 160) PK
       * array ptsto (bits.of_Z 32 1) pk kb * R)%sep m).
    split; [exact Wf_nat.lt_wf|].
    split.
    { assert (E256 : u i = 256) by reflexivity.
      exists (Z.to_nat (u i)), i, st, (Zmod.of_Z _ 0), (Zmod.of_Z _ 1), (Zmod.of_Z _ 1), (Zmod.of_Z _ 0).
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      rewrite E256, E0. split; [apply Z.le_refl|]. split; [left; reflexivity|].
      split; [split; intros Hx; [exfalso; vm_compute in Hx; discriminate | exfalso; exact (Z.lt_irrefl 0 Hx)]|].
      split; cycle 1; [ecancel_assumption|].
      vm_compute. reflexivity. }
    try clear E0; try clear H5.
    intros vv t m' l' (iw & sw & A & B & C & D & -> & -> & -> & Hib & Hsw & Hiff & HR & Hm).
    eexists; split; [repeat straightline|].
    split.
    - intros Hnz. repeat straightline.
      assert (Hi : u i = u iw - 1) by (subst i; apply sub1_unsigned; exact Hnz).
     
      call_with Hstep.
      { split; [ecancel_assumption|]. split; [|exact Hsw].
        match goal with H : length kb = 32%nat |- _ => rewrite H end. clear -Hi Hib; lia. }
      destruct H2 as (st' & Ha2 & Ha0 & Hst' & RX' & RY' & RZ' & RT' & Hmod & Hm2). subst a2 a0.
      pose proof (step_model_spec Dc A B C D PX PY PZ PT PK _ _ _ H1 eq_refl Hmod) as HU.
      cbn [uP4] in HU.
      assert (Hiw : 0 < u iw) by (apply pos_of_nz; exact Hnz).
      pose proof (inv_step (le_combine kb) (u iw) (u sw) (Z.testbit (le_combine kb) (u i)) (uP A B C D) _ (uP PX PY PZ PT)
                    Hk0 Hiw Hsw Hiff HR ltac:(rewrite Hi; reflexivity) HU) as (Hs' & Hiff' & HR').
      rewrite <- Hi in Hiff', HR'.
      rewrite <- Hst' in Hs', Hiff'.
      eexists; split; [reflexivity|].
      exists (Z.to_nat (u i)). split; [|clear -Hi Hiw; lia].
      exists i, st', RX', RY', RZ', RT'.
      split; [reflexivity|]. split; [reflexivity|].
      split; [solve [repeat straightline]|].
      split; [clear -Hi Hib; lia|].
      split; [exact Hs'|]. split; [exact Hiff'|]. split; [exact HR'|].
      ecancel_assumption.
    - intros Hzr. repeat straightline.
      exists A, B, C, D. split; cycle 1; [ecancel_assumption|].
      change (uP A B C D) with (uPF A B C D). rewrite HR, Hzr, Z.pow_0_r, Z.div_1_r. reflexivity.
  Qed.
End Proofs.

#[global] Existing Instances spec_of_ge_smul.
