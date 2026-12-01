(** Jalon 5.3 : [vf_right] ([src/verify/Verify5Code.v]) : R := 8·(R + [k]A). *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519 Ed25519Code Verify5Code.
From AizelinSBProofs Require Import Ed25519Point Ed25519PointZ Ed25519Fe Ed25519SmulLoop Ed25519Dbl3 Sc25519 Ed25519ScCheck Ed25519VerifyMem.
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
Local Notation bytes p bs := (array ptsto (bits.of_Z 32 1) p bs).

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).

  Instance spec_of_vf_right : spec_of "vf_right" :=
    fnspec! "vf_right" (pR pA pAcc pk pC : bits 32) /
        (Dc SQ BX BY BZ BT BK AX AY AZ AT AK RX RY RZ RT C0 C1 C2 C3 C4 : F) (r0 r1 r2 r3 r4 r5 r6 r7 : bits 32) R,
    { requires tr mem :=
        (Cst pC Dc SQ BX BY BZ BT BK * CbE pA AX AY AZ AT AK * PtE pR RX RY RZ RT * CbN pAcc C0 C1 C2 C3 C4
         * S8 pk r0 r1 r2 r3 r4 r5 r6 r7 * R)%sep mem /\
        u Dc = d /\ AK = ((AT + AT) * Dc)%Zmod;
      ensures tr' mem' := tr' = tr /\
        exists R0 R1 R2 R3 D0 D1 D2 D3 D4 : F,
          uP R0 R1 R2 R3 = pmul 8 (padd (uP RX RY RZ RT) (pmul (valw [r0; r1; r2; r3; r4; r5; r6; r7]) (uP AX AY AZ AT))) /\
          (Cst pC Dc SQ BX BY BZ BT BK * CbE pA AX AY AZ AT AK * PtE pR R0 R1 R2 R3 * CbE pAcc D0 D1 D2 D3 D4
           * S8 pk r0 r1 r2 r3 r4 r5 r6 r7 * R)%sep mem' }.

  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.
  Local Hint Resolve fe_drop_bounds : ecancel_impl.
  Ltac call_as H tr1 m1 rets Hp :=
    eapply WeakestPreconditionProperties.Proper_call; cycle -1;
      [ eapply H | .. ]; [ .. | intros tr1 m1 rets Hp].

  Lemma vf_right_ok functions :
    map.get functions "vf_right" = Some vf_right ->
    spec_of_ge_smul functions -> spec_of_fe_const0 functions -> spec_of_ge_cache functions ->
    spec_of_ge_add functions -> spec_of_ge_dbl3 functions -> spec_of_vf_right functions.
  Proof.
    intros Hf Hsm Hc0 Hca Hadd Hd3.
    intros pR pA pAcc pk pC Dc SQ BX BY BZ BT BK AX AY AZ AT AK RX RY RZ RT C0 C1 C2 C3 C4 r0 r1 r2 r3 r4 r5 r6 r7 R tr mem (Hm & Hd & HAK).
    eapply start_func; [exact Hf|]. cbv match beta delta [WeakestPrecondition.func vf_right].
    repeat straightline.
    seprewrite_in (S8_bytes pk r0 r1 r2 r3 r4 r5 r6 r7) Hm.
    cbv [Cst CbE CbN PtE PtN] in Hm.
    call_as Hsm tr1 m1 rets1 Hp1.
    { split; [ecancel_assumption|]. split; [apply length_lbs|]. split; [exact Hd|first [exact HAK | reflexivity]]. }
    destruct Hp1 as (-> & -> & X1 & Y1 & Z1 & T1 & Hu1 & Hm1).
    repeat straightline.
    call_as Hc0 tr2 m2 rets2 Hp2. { ecancel_assumption. }
    destruct Hp2 as (-> & -> & Hm2).
    repeat straightline.
    call_as Hca tr3 m3 rets3 Hp3. { ecancel_assumption. }
    destruct Hp3 as (-> & -> & Hm3).
    repeat straightline.
    call_as Hadd tr4 m4 rets4 Hp4. { ecancel_assumption. }
    destruct Hp4 as (-> & -> & X3 & Y3 & Z3 & T3 & Hg3 & Hm4).
    repeat straightline.
    call_as Hd3 tr5 m5 rets5 Hp5. { split; [ecancel_assumption|exact Hd]. }
    destruct Hp5 as (-> & -> & X5 & Y5 & Z5 & T5 & Hu5 & Hm5).
    repeat straightline.
    eexists X5, Y5, Z5, T5, _, _, _, _, _. split.
    - rewrite Hu5. f_equal.
      rewrite (ge_add_padd Dc RX RY RZ RT X1 Y1 Z1 T1 _ X3 Y3 Z3 T3 Hd ltac:(reflexivity) Hg3).
      rewrite Hu1, le_combine_lbs. reflexivity.
    - seprewrite (S8_bytes pk r0 r1 r2 r3 r4 r5 r6 r7). cbv [Cst CbE CbN PtE PtN]. ecancel_assumption.
  Qed.
End Proofs.

#[global] Existing Instances spec_of_vf_right.

Print Assumptions vf_right_ok.
