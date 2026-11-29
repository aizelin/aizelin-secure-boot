(** Jalon 4 : [ge_recover_x] (abscisse d'un point, RFC 8032 §5.1.3) calcule [Ed25519.recover_x]. *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
Require Import Crypto.Bedrock.Group.AdditionChains.
From AizelinSB Require Import Ed25519 Ed25519Code Sc25519Code.
From AizelinSBProofs Require Import Field25519Bridge Field25519Codec Ed25519Calls Ed25519DecodeZ Bytes
  Ed25519Fe Ed25519Pow Ed25519PointZ Bits.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep25519.
Local Existing Instance frep25519_ok.

Local Notation F := (Zmod Specs.Field.M).
Local Notation FE := (Compilation2.FElem (Some tight_bounds)).
Local Notation FN := (Compilation2.FElem None).
Local Notation u := Zmod.unsigned.
Local Notation bytes p bs := (array ptsto (bits.of_Z 32 1) p bs).

(** Constantes masquées à [lia]. *)
Definition is_d (x : Z) : Prop := x = d.
Definition is_sq (x : Z) : Prop := x = sqrt_m1.

(** Valeurs des fonctions dérivées par Rupicola. *)
Lemma fe_x2pre_val (Dc Y N0 W0 N W : F) : fe_x2pre_gallina Dc Y N0 W0 = \<N, W\> ->
  u N = fsub (fmul (u Y) (u Y)) 1 /\ u W = fadd (fmul (u Dc) (fmul (u Y) (u Y))) 1.
Proof.
  intros H. cbv [fe_x2pre_gallina nlet stack] in H. rewrite !Zmod.pow_2_r in H. inversion H; subst; clear H.
  rewrite !umul, !usub, !uadd, !umul. rewrite Zmod.unsigned_of_Z. change (1 mod Specs.Field.M) with 1.
  unfold fmul, fsub, fadd. pose proof p_pos. split.
  - rewrite Z.mul_1_r. rewrite Z.mod_mod by lia. reflexivity.
  - rewrite Z.mul_1_r. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma fe_mul2_val (X Y Z : F) : u (fe_mul2_gallina X Y Z) = fmul (u X) (u Y).
Proof. cbv [fe_mul2_gallina nlet]. apply umul. Qed.
Lemma fe_sq_val (X U : F) : u (fe_sq_gallina X U) = fmul (u X) (u X).
Proof. cbv [fe_sq_gallina nlet]. rewrite Zmod.pow_2_r. apply umul. Qed.
Lemma fe_neg_val (X Z : F) : u (fe_neg_gallina X Z) = fsub 0 (u X).
Proof.
  cbv [fe_neg_gallina nlet stack]. rewrite umul, usub, !Zmod.unsigned_of_Z. change (0 mod Specs.Field.M) with 0.
  change (1 mod Specs.Field.M) with 1. unfold fmul, fsub. pose proof p_pos. rewrite Z.mul_1_r, Z.mod_mod by lia. reflexivity.
Qed.
Lemma fe_const0_val (Z0 : F) : u (fe_const0_gallina Z0) = 0.
Proof. reflexivity. Qed.
Lemma fe_copy1_val (X Z0 : F) : fe_copy1_gallina X Z0 = X.
Proof. reflexivity. Qed.
Lemma exp_val (X : F) : u (AdditionChains.exp (2 ^ 252 - 2) X) = powmod (u X) (2 ^ 252 - 2).
Proof.
  unfold AdditionChains.exp. rewrite Zmod.unsigned_pow_nonneg_r by (vm_compute; discriminate).
  change (2 ^ 252 - 2) with (Z.pos (2 ^ 252 - 2)). cbn [powmod]. rewrite powmod_pos_spec. f_equal; try exact M_is_p.
Qed.

Lemma u_range (X : F) : 0 <= u X < p.
Proof. pose proof (Zmod.unsigned_pos_bound X ltac:(vm_compute; reflexivity)) as H. rewrite <- M_is_p. exact H. Qed.

Lemma map_unsigned_inj' (l1 l2 : list byte) : List.map byte.unsigned l1 = List.map byte.unsigned l2 -> l1 = l2.
Proof.
  revert l2; induction l1 as [|a l1 IH]; intros [|b l2] E; cbn in E; try discriminate; [reflexivity|].
  injection E as E1 E2. f_equal; [apply byte.unsigned_inj; exact E1 | apply IH; exact E2].
Qed.

(** Égalité de deux encodages de 32 octets = égalité des valeurs. *)
Lemma bytes_eq_val (bs1 bs2 : list byte) a b : 0 <= a < p -> 0 <= b < p ->
  List.map byte.unsigned bs1 = Z_to_le a 32 -> List.map byte.unsigned bs2 = Z_to_le b 32 ->
  (bs1 = bs2 <-> a = b).
Proof.
  intros Ha Hb H1 H2. split.
  - intros ->. rewrite H2 in H1. apply (f_equal le_to_Z) in H1. rewrite !le_to_Z_Z_to_le in H1 by lia.
    change (2 ^ (8 * Z.of_nat 32)) with (2 ^ 256) in H1.
    assert (p < 2 ^ 256) by (vm_compute; reflexivity). rewrite !Z.mod_small in H1 by lia. lia.
  - intros <-. apply map_unsigned_inj'. rewrite H1, H2. reflexivity.
Qed.

Lemma load_byte0 {mem : map.map (bits 32) Byte.byte} {mem_ok : map.ok mem} (m : mem) (p : bits 32) xs R :
  (bytes p xs * R)%sep m -> (0 < List.length xs)%nat ->
  Memory.load access_size.one m p = Some (bits.of_Z 32 (byte.unsigned (nth 0 xs (byte.of_Z 0)))).
Proof.
  intros H Hl. pose proof (load_byte m p (bits.of_Z 32 0) xs R H ltac:(change (u (bits.of_Z 32 0)) with 0; lia)) as E.
  rewrite Zmod.add_0_r in E. exact E.
Qed.

Lemma byte0_parity (bs : list byte) (a : Z) : 0 <= a -> List.map byte.unsigned bs = Z_to_le a 32 ->
  Z.land (byte.unsigned (nth 0 bs (byte.of_Z 0))) 1 = a mod 2.
Proof.
  intros Ha H. destruct bs as [|b bs]; [discriminate|]. cbn in H. injection H as Hb _. cbn [nth]. rewrite Hb.
  change 1 with (Z.ones 1). rewrite Z.land_ones by lia. change (2 ^ 1) with 2.
  rewrite <- Znumtheory.Zmod_div_mod; [reflexivity|lia|lia|exists 128; reflexivity].
Qed.

Lemma bit_word_and (a b : bits 32) : u (Zmod.and a b) = Z.land (u a) (u b).
Proof. apply bits.unsigned_and. Qed.
Lemma bit_word_or (a b : bits 32) : u (Zmod.or a b) = Z.lor (u a) (u b).
Proof. apply bits.unsigned_or. Qed.
Lemma bit_word_xor (a b : bits 32) : u (Zmod.xor a b) = Z.lxor (u a) (u b).
Proof. apply bits.unsigned_xor. Qed.

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).

  Instance spec_of_ge_recover_x : spec_of "ge_recover_x" :=
    fnspec! "ge_recover_x" (pX pY pC pW sign : bits 32) / (X0 Y Dc SQ S0 S1 S2 S3 : F) (b1 b2 : list byte) R ~> ok,
    { requires tr mem :=
        (FN pX X0 * FE pY Y * FE pC Dc * FE (pC .+ 40) SQ * FN pW S0 * FN (pW .+ 40) S1 * FN (pW .+ 80) S2
         * FN (pW .+ 120) S3 * bytes (pW .+ 160) b1 * bytes (pW .+ 192) b2 * R)%sep mem /\
        List.length b1 = 32%nat /\ List.length b2 = 32%nat /\ is_d (u Dc) /\ is_sq (u SQ) /\ (u sign = 0 \/ u sign = 1);
      ensures tr' mem' := tr' = tr /\ (u ok = 0 \/ u ok = 1) /\
        exists (X S0' S1' S2' S3' : F) (b1' b2' : list byte),
          (if u ok =? 1 then recover_x (u Y) (u sign) = Some (u X) else recover_x (u Y) (u sign) = None) /\
          List.length b1' = 32%nat /\ List.length b2' = 32%nat /\
          (FE pX X * FE pY Y * FE pC Dc * FE (pC .+ 40) SQ * FN pW S0' * FN (pW .+ 40) S1' * FN (pW .+ 80) S2'
           * FN (pW .+ 120) S3' * bytes (pW .+ 160) b1' * bytes (pW .+ 192) b2' * R)%sep mem' }.

  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.
  Lemma fe_drop_bounds (a : bits 32) (x : F) : Lift1Prop.impl1 (FE a x) (FN a x).
  Proof. eapply drop_bounds_FElem. Qed.
  Local Hint Resolve fe_drop_bounds : ecancel_impl.
  Ltac call_with H :=
    eapply WeakestPreconditionProperties.Proper_call; cycle -1;
      [ eapply H | .. ]; [ .. | intros ? ? ? ?].

  Lemma ge_recover_x_ok functions :
    map.get functions "ge_recover_x" = Some ge_recover_x ->
    spec_of_fe_x2pre functions ->
    map.get functions "fe25519_inv" = Some (AdditionChains.fe25519_inv (field_parameters:=field_parameters)) ->
    spec_of_UnOp un_square functions -> spec_of_BinOp bin_mul functions ->
    spec_of_fe_mul2 functions -> spec_of_fe_const0 functions ->
    map.get functions "fe25519_to_bytes" = Some fe25519_to_bytes ->
    spec_of_bytes_eq functions -> spec_of_pow22523 functions -> spec_of_fe_sq functions ->
    spec_of_fe_copy1 functions -> spec_of_fe_neg functions ->
    spec_of_ge_recover_x functions.
  Proof.
    intros Hf Hx2 Hinv Hsqr Hmul Hm2 Hc0 Htb Heq Hpow Hsq Hcp Hneg.
    intros pX pY pC pW sign X0 Y Dc SQ S0 S1 S2 S3 b1 b2 R tr mem (Hm & Hl1 & Hl2 & Hd & Hsq' & Hsg).
    eapply start_func; [exact Hf|]. cbv match beta delta [WeakestPrecondition.func ge_recover_x].
    repeat straightline.
    call_with Hx2. { ecancel_assumption. }
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [| eapply (fe25519_inv_Z functions Hinv Hsqr Hmul); ecancel_assumption].
    intros ? ? ? (-> & -> & Q & HQ & HmQ).
    repeat straightline.
    call_with Hm2. { ecancel_assumption. }
    repeat straightline.
    call_with Hc0. { ecancel_assumption. }
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [| eapply (call_to_bytes functions Htb); [ecancel_assumption | exact Hl1] ].
    intros ? ? ? (-> & -> & bz & Hbz & Hlbz & Hmz).
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [| eapply (call_to_bytes functions Htb); [ecancel_assumption | exact Hl2] ].
    intros ? ? ? (-> & -> & bx2 & Hbx2 & Hlbx2 & Hmx2).
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [| eapply Heq ].
    2: { split; [ecancel_assumption|]. split; [ecancel_assumption|]. rewrite Hlbz, Hlbx2. split; reflexivity. }
    intros ? ? ? (z & -> & -> & -> & Hz01 & Hziff).
    repeat straightline.
    call_with Hpow. { ecancel_assumption. }
    repeat straightline.
    call_with Hsq. { ecancel_assumption. }
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [| eapply (call_to_bytes functions Htb); [ecancel_assumption | exact Hlbz] ].
    intros ? ? ? (-> & -> & bu & Hbu & Hlbu & Hmu).
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [| eapply Heq ].
    2: { split; [ecancel_assumption|]. split; [ecancel_assumption|]. rewrite Hlbu, Hlbx2. split; reflexivity. }
    intros ? ? ? (e1 & -> & -> & -> & He101 & He1iff).
    repeat straightline.
    call_with Hm2. { ecancel_assumption. }
    repeat straightline.
    call_with Hsq. { ecancel_assumption. }
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [| eapply (call_to_bytes functions Htb); [ecancel_assumption | exact Hlbu] ].
    intros ? ? ? (-> & -> & bu2 & Hbu2 & Hlbu2 & Hmu2).
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [| eapply Heq ].
    2: { split; [ecancel_assumption|]. split; [ecancel_assumption|]. rewrite Hlbu2, Hlbx2. split; reflexivity. }
    intros ? ? ? (e2 & -> & -> & -> & He201 & He2iff).
    repeat straightline.
    (* Faits entiers, communs aux branches. *)
    pose proof (u_range Y) as Hy.
    pose proof (fe_x2pre_val _ _ _ _ _ _ H1) as [HN HW].
    set (X2 := fe_mul2_gallina x Q S3) in *.
    set (X1 := AdditionChains.exp (2 ^ 252 - 2) X2) in *.
    set (X1' := fe_mul2_gallina X1 SQ x0) in *.
    assert (F1 : u X2 = fmul (fsub (fmul (u Y) (u Y)) 1) (finv (fadd (fmul (u Dc) (fmul (u Y) (u Y))) 1)))
      by (subst X2; rewrite fe_mul2_val, HQ, HN, HW; reflexivity).
    assert (F2 : u z = 1 <-> u X2 = 0).
    { rewrite Hziff. apply (bytes_eq_val bx2 bz (u X2) 0); [apply u_range | split; [lia | apply p_pos] | exact Hbx2 |].
      rewrite Hbz, fe_const0_val. reflexivity. }
    assert (F3 : u X1 = powmod (u X2) (2 ^ 252 - 2)) by (subst X1; apply exp_val).
    rewrite fe_sq_val in Hbu, Hbu2.
    assert (F4 : u e1 = 1 <-> fmul (u X1) (u X1) = u X2).
    { rewrite He1iff. apply (bytes_eq_val bu bx2); [apply fmul_range | apply u_range | exact Hbu | exact Hbx2]. }
    assert (F5 : u X1' = fmul (u X1) (u SQ)) by (subst X1'; apply fe_mul2_val).
    assert (F6 : u e2 = 1 <-> fmul (u X1') (u X1') = u X2).
    { rewrite He2iff. apply (bytes_eq_val bu2 bx2); [apply fmul_range | apply u_range | exact Hbu2 | exact Hbx2]. }
    clear Hziff He1iff He2iff Hbu Hbu2 Hbx2 Hbz HN HW HQ H1.
    split_if ltac:(repeat straightline).
    - (* e1 <> 0 : X reste la première racine *)
      intros He1nz. repeat straightline.
      call_with Hneg. { ecancel_assumption. }
      repeat straightline.
      eapply WeakestPreconditionProperties.Proper_call; [| eapply (call_to_bytes functions Htb); [ecancel_assumption | exact Hlbu2] ].
      intros ? ? ? (-> & -> & bp & Hbp & Hlbp & Hmp).
      repeat straightline.
      eexists; split.
      { repeat first [ progress straightline | (eexists; split; [eapply load_byte0; [ecancel_assumption | rewrite Hlbp; apply Nat.lt_0_succ] |]) ]. }
      repeat straightline.
      match goal with |- WeakestPrecondition.cmd _ _ _ _ _ _ => idtac end.
      split_if ltac:(repeat straightline).
      + intros Hflip. repeat straightline. set (NEG := fe_neg_gallina X1 Q) in *. call_with Hcp. { ecancel_assumption. }
        set (Xf := fe_copy1_gallina NEG X1) in *.
        repeat straightline.
        set (par := Zmod.and (word_of_byte (nth 0 bp (byte.of_Z 0))) (Zmod.of_Z (2 ^ 32) 1)) in *.
        assert (HXc : u X1 = (if u e1 =? 1 then u X1 else u X1')) .
        { destruct He101 as [E|E]; [exfalso; apply He1nz; exact E|]. idtac "d2". rewrite E. idtac "d3". cbn [Z.eqb Pos.eqb]. idtac "d4". reflexivity. }
        assert (Hpar : u par = u X1 mod 2).
        { subst par. rewrite bit_word_and. change (u (Zmod.of_Z (2 ^ 32) 1)) with 1.
          rewrite Zmod.unsigned_of_Z, Z.mod_small by (pose proof (byte.unsigned_range (nth 0 bp (byte.of_Z 0))); lia).
          apply byte0_parity; [apply u_range | exact Hbp]. }
        assert (HXf : u Xf = (if u par =? u sign then u X1 else fsub 0 (u X1))) by (subst Xf NEG; rewrite fe_copy1_val, fe_neg_val; destruct (Z.eqb_spec (u par) (u sign)) as [E|E]; [exfalso; apply Hflip; try subst v; rewrite bit_word_xor, E; apply Z.lxor_nilpotent | reflexivity]).
        assert (Hok : u ok = Z.land (Z.lor (u e1) (u e2)) (Z.lxor (Z.land (u z) (u sign)) 1)).
        { subst ok. rewrite bit_word_and, bit_word_or, bit_word_xor, bit_word_and. reflexivity. }
        pose proof (recover_final (u Dc) (u SQ) (u Y) (u sign) (u X2) (u X1) (u X1') (u X1) (u Xf) (u e1) (u e2) (u z) (u ok) (u par)
                      (conj H H0) Hsg Hz01 He101 He201 F1 F2 F3 F4 F5 F6 HXc Hpar HXf Hok) as [Hok01 Hres].
        unfold is_d in Hd. unfold is_sq in Hsq'. rewrite Hd, Hsq', <- recover_gen_eq in Hres.
        split; [exact Hok01|].
        exists Xf, (fe_sq_gallina X1' (fe_sq_gallina X1 (fe_const0_gallina x))), X1', (fe_neg_gallina X1 Q), X2, bp, bx2. split; [exact Hres|]. split; [|split]. 3: ecancel_assumption. all: eassumption.
      + intros Hnoflip.
        repeat straightline.
        set (par := Zmod.and (word_of_byte (nth 0 bp (byte.of_Z 0))) (Zmod.of_Z (2 ^ 32) 1)) in *.
        assert (HXc : u X1 = (if u e1 =? 1 then u X1 else u X1')) .
        { destruct He101 as [E|E]; [exfalso; apply He1nz; exact E|]. rewrite E. cbn [Z.eqb Pos.eqb]. reflexivity. }
        assert (Hpar : u par = u X1 mod 2).
        { subst par. rewrite bit_word_and. change (u (Zmod.of_Z (2 ^ 32) 1)) with 1.
          rewrite Zmod.unsigned_of_Z, Z.mod_small by (pose proof (byte.unsigned_range (nth 0 bp (byte.of_Z 0))); lia).
          apply byte0_parity; [apply u_range | exact Hbp]. }
        assert (HXf : u X1 = (if u par =? u sign then u X1 else fsub 0 (u X1))).
        { assert (Eq : u par = u sign).
          { unfold v in Hnoflip. rewrite bit_word_xor in Hnoflip. exact (Z.lxor_eq _ _ Hnoflip). }
          rewrite Eq, Z.eqb_refl. reflexivity. }
        assert (Hok : u ok = Z.land (Z.lor (u e1) (u e2)) (Z.lxor (Z.land (u z) (u sign)) 1)).
        { subst ok. rewrite bit_word_and, bit_word_or, bit_word_xor, bit_word_and. reflexivity. }
        pose proof (recover_final (u Dc) (u SQ) (u Y) (u sign) (u X2) (u X1) (u X1') (u X1) (u X1) (u e1) (u e2) (u z) (u ok) (u par)
                      (conj H H0) Hsg Hz01 He101 He201 F1 F2 F3 F4 F5 F6 HXc Hpar HXf Hok) as [Hok01 Hres].
        unfold is_d in Hd. unfold is_sq in Hsq'. rewrite Hd, Hsq', <- recover_gen_eq in Hres.
        split; [exact Hok01|].
        exists X1, (fe_sq_gallina X1' (fe_sq_gallina X1 (fe_const0_gallina x))), X1', (fe_neg_gallina X1 Q), X2, bp, bx2. split; [exact Hres|]. split; [|split]. 3: ecancel_assumption. all: eassumption.
    - (* e1 = 0 : X := X' *)
      intros He1z. repeat straightline. call_with Hcp. { ecancel_assumption. }
      repeat straightline.
      set (Xc := fe_copy1_gallina X1' X1) in *.
      call_with Hneg. { ecancel_assumption. }
      repeat straightline.
      eapply WeakestPreconditionProperties.Proper_call; [| eapply (call_to_bytes functions Htb); [ecancel_assumption | exact Hlbu2] ].
      intros ? ? ? (-> & -> & bp & Hbp & Hlbp & Hmp).
      repeat straightline.
      eexists; split.
      { repeat first [ progress straightline | (eexists; split; [eapply load_byte0; [ecancel_assumption | rewrite Hlbp; apply Nat.lt_0_succ] |]) ]. }
      repeat straightline.
      match goal with |- WeakestPrecondition.cmd _ _ _ _ _ _ => idtac end.
      split_if ltac:(repeat straightline).
      + intros Hflip. repeat straightline. set (NEG := fe_neg_gallina Xc Q) in *. call_with Hcp. { ecancel_assumption. }
        set (Xf := fe_copy1_gallina NEG Xc) in *.
        repeat straightline.
        set (par := Zmod.and (word_of_byte (nth 0 bp (byte.of_Z 0))) (Zmod.of_Z (2 ^ 32) 1)) in *.
        assert (HXc : u Xc = (if u e1 =? 1 then u X1 else u X1')).
        { subst Xc. rewrite fe_copy1_val, He1z. cbn [Z.eqb Pos.eqb]. reflexivity. }
        assert (Hpar : u par = u Xc mod 2).
        { subst par. rewrite bit_word_and. change (u (Zmod.of_Z (2 ^ 32) 1)) with 1.
          rewrite Zmod.unsigned_of_Z, Z.mod_small by (pose proof (byte.unsigned_range (nth 0 bp (byte.of_Z 0))); lia).
          apply byte0_parity; [apply u_range | exact Hbp]. }
        assert (HXf : u Xf =(if u par =? u sign then u Xc else fsub 0 (u Xc))) by (subst Xf NEG; rewrite fe_copy1_val, fe_neg_val; destruct (Z.eqb_spec (u par) (u sign)) as [E|E]; [exfalso; apply Hflip; try subst v; rewrite bit_word_xor, E; apply Z.lxor_nilpotent | reflexivity]).
        assert (Hok : u ok = Z.land (Z.lor (u e1) (u e2)) (Z.lxor (Z.land (u z) (u sign)) 1)).
        { subst ok. rewrite bit_word_and, bit_word_or, bit_word_xor, bit_word_and. reflexivity. }
        pose proof (recover_final (u Dc) (u SQ) (u Y) (u sign) (u X2) (u X1) (u X1') (u Xc) (u Xf) (u e1) (u e2) (u z) (u ok) (u par)
                      (conj H H0) Hsg Hz01 He101 He201 F1 F2 F3 F4 F5 F6 HXc Hpar HXf Hok) as [Hok01 Hres].
        unfold is_d in Hd. unfold is_sq in Hsq'. rewrite Hd, Hsq', <- recover_gen_eq in Hres.
        split; [exact Hok01|].
        exists Xf, (fe_sq_gallina X1' (fe_sq_gallina X1 (fe_const0_gallina x))), X1', (fe_neg_gallina Xc Q), X2, bp, bx2. split; [exact Hres|]. split; [|split]. 3: ecancel_assumption. all: eassumption.
      + intros Hnoflip.
        repeat straightline.
        set (par := Zmod.and (word_of_byte (nth 0 bp (byte.of_Z 0))) (Zmod.of_Z (2 ^ 32) 1)) in *.
        assert (HXc : u Xc = (if u e1 =? 1 then u X1 else u X1')).
        { subst Xc. rewrite fe_copy1_val, He1z. cbn [Z.eqb Pos.eqb]. reflexivity. }
        assert (Hpar : u par = u Xc mod 2).
        { subst par. rewrite bit_word_and. change (u (Zmod.of_Z (2 ^ 32) 1)) with 1.
          rewrite Zmod.unsigned_of_Z, Z.mod_small by (pose proof (byte.unsigned_range (nth 0 bp (byte.of_Z 0))); lia).
          apply byte0_parity; [apply u_range | exact Hbp]. }
        assert (HXf : u Xc =(if u par =? u sign then u Xc else fsub 0 (u Xc))).
        { assert (Eq : u par = u sign).
          { unfold v in Hnoflip. rewrite bit_word_xor in Hnoflip. exact (Z.lxor_eq _ _ Hnoflip). }
          rewrite Eq, Z.eqb_refl. reflexivity. }
        assert (Hok : u ok = Z.land (Z.lor (u e1) (u e2)) (Z.lxor (Z.land (u z) (u sign)) 1)).
        { subst ok. rewrite bit_word_and, bit_word_or, bit_word_xor, bit_word_and. reflexivity. }
        pose proof (recover_final (u Dc) (u SQ) (u Y) (u sign) (u X2) (u X1) (u X1') (u Xc) (u Xc) (u e1) (u e2) (u z) (u ok) (u par)
                      (conj H H0) Hsg Hz01 He101 He201 F1 F2 F3 F4 F5 F6 HXc Hpar HXf Hok) as [Hok01 Hres].
        unfold is_d in Hd. unfold is_sq in Hsq'. rewrite Hd, Hsq', <- recover_gen_eq in Hres.
        split; [exact Hok01|].
        exists Xc, (fe_sq_gallina X1' (fe_sq_gallina X1 (fe_const0_gallina x))), X1', (fe_neg_gallina Xc Q), X2, bp, bx2. split; [exact Hres|]. split; [|split]. 3: ecancel_assumption. all: eassumption.
  Qed.
End Proofs.

#[global] Existing Instances spec_of_ge_recover_x.
