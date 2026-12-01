(** Jalon 5.3 : [vf_left] ([src/verify/Verify5Code.v]) : L := 8·[S]B. *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519 Ed25519Code Verify5Code.
From AizelinSBProofs Require Import Ed25519Point Ed25519PointZ Ed25519SmulLoop Ed25519Dbl3 Ed25519VerifyMem.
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

  Instance spec_of_vf_left : spec_of "vf_left" :=
    fnspec! "vf_left" (pL pS pC : bits 32) / (Dc SQ BX BY BZ BT BK L0 L1 L2 L3 : F) (Sb : list byte) R,
    { requires tr mem :=
        (Cst pC Dc SQ BX BY BZ BT BK * PtN pL L0 L1 L2 L3 * bytes pS Sb * R)%sep mem /\
        List.length Sb = 32%nat /\ u Dc = d /\ uP BX BY BZ BT = Ed25519.B /\ BK = ((BT + BT) * Dc)%Zmod;
      ensures tr' mem' := tr' = tr /\
        exists L0' L1' L2' L3' : F,
          uP L0' L1' L2' L3' = pmul 8 (pmul (le_combine Sb) Ed25519.B) /\
          (Cst pC Dc SQ BX BY BZ BT BK * PtE pL L0' L1' L2' L3' * bytes pS Sb * R)%sep mem' }.

  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.
  Local Hint Resolve fe_drop_bounds : ecancel_impl.
  Ltac call_as H tr1 m1 rets Hp :=
    eapply WeakestPreconditionProperties.Proper_call; cycle -1;
      [ eapply H | .. ]; [ .. | intros tr1 m1 rets Hp].

  Lemma vf_left_ok functions :
    map.get functions "vf_left" = Some vf_left ->
    spec_of_ge_smul functions -> spec_of_ge_dbl3 functions -> spec_of_vf_left functions.
  Proof.
    intros Hf Hsm Hd3.
    intros pL pS pC Dc SQ BX BY BZ BT BK L0 L1 L2 L3 Sb R tr mem (Hm & Hl & Hd & HB & HK).
    eapply start_func; [exact Hf|]. cbv match beta delta [WeakestPrecondition.func vf_left].
    repeat straightline.
    cbv [Cst CbE PtE PtN] in Hm.
    call_as Hsm tr1 m1 rets1 Hp1. { split; [ecancel_assumption|]. repeat split; assumption. }
    destruct Hp1 as (-> & -> & X1 & Y1 & Z1 & T1 & Hu1 & Hm1).
    repeat straightline.
    call_as Hd3 tr2 m2 rets2 Hp2. { split; [ecancel_assumption|assumption]. }
    destruct Hp2 as (-> & -> & X2 & Y2 & Z2 & T2 & Hu2 & Hm2).
    repeat straightline.
    eexists X2, Y2, Z2, T2. split.
    - rewrite Hu2, Hu1, HB. reflexivity.
    - cbv [Cst CbE PtE PtN]. ecancel_assumption.
  Qed.
End Proofs.

#[global] Existing Instances spec_of_vf_left.

Print Assumptions vf_left_ok.
