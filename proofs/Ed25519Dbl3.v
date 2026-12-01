(** Jalon 5.2 : [ge_dbl3] ([src/verify/Verify5Code.v]) : R := 8·R, valeurs de [Ed25519.pmul 8]. *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519 Ed25519Code Verify5Code.
From AizelinSBProofs Require Import Ed25519Point Ed25519PointZ.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep25519.
Local Existing Instance frep25519_ok.

Local Notation F := (Zmod Specs.Field.M).
Local Notation FE := (Compilation2.FElem (Some tight_bounds)).
Local Notation u := Zmod.unsigned.

(** [pmul 8] = trois doublements. *)
Lemma pmul_8 P : pmul 8 P = padd (padd (padd P P) (padd P P)) (padd (padd P P) (padd P P)).
Proof.
  change 8 with (2 * 4). rewrite pmul_double by lia.
  change 4 with (2 * 2). rewrite pmul_double by lia.
  change 2 with (2 * 1). rewrite pmul_double by lia.
  rewrite pmul_1. reflexivity.
Qed.

Lemma dbl3_model (Dc X Y Z T X1 Y1 Z1 T1 X2 Y2 Z2 T2 X3 Y3 Z3 T3 : F) :
  u Dc = d ->
  ge_dbl_gallina Dc X Y Z T = \<X1, Y1, Z1, T1\> ->
  ge_dbl_gallina Dc X1 Y1 Z1 T1 = \<X2, Y2, Z2, T2\> ->
  ge_dbl_gallina Dc X2 Y2 Z2 T2 = \<X3, Y3, Z3, T3\> ->
  uP X3 Y3 Z3 T3 = pmul 8 (uP X Y Z T).
Proof.
  intros Hd H1 H2 H3.
  rewrite (ge_dbl_padd Dc _ _ _ _ _ _ _ _ Hd H3), (ge_dbl_padd Dc _ _ _ _ _ _ _ _ Hd H2),
    (ge_dbl_padd Dc _ _ _ _ _ _ _ _ Hd H1), pmul_8.
  reflexivity.
Qed.

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).

  Instance spec_of_ge_dbl3 : spec_of "ge_dbl3" :=
    fnspec! "ge_dbl3" (pD pR : bits 32) / (Dc RX RY RZ RT : F) R,
    { requires tr mem :=
        (FE pD Dc * FE pR RX * FE (pR .+ 40) RY * FE (pR .+ 80) RZ * FE (pR .+ 120) RT * R)%sep mem /\ u Dc = d;
      ensures tr' mem' := tr' = tr /\
        exists RX' RY' RZ' RT' : F,
          uP RX' RY' RZ' RT' = pmul 8 (uP RX RY RZ RT) /\
          (FE pD Dc * FE pR RX' * FE (pR .+ 40) RY' * FE (pR .+ 80) RZ' * FE (pR .+ 120) RT' * R)%sep mem' }.

  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.

  Ltac call_with H :=
    eapply WeakestPreconditionProperties.Proper_call; cycle -1;
      [ eapply H | .. ]; [ .. | intros ? ? ? ?].

  Lemma ge_dbl3_ok functions :
    map.get functions "ge_dbl3" = Some ge_dbl3 -> spec_of_ge_dbl functions -> spec_of_ge_dbl3 functions.
  Proof.
    intros Hf Hdbl.
    repeat intro. eapply start_func; [exact Hf|]. cbv match beta delta [WeakestPrecondition.func ge_dbl3].
    repeat straightline.
    call_with Hdbl. { ecancel_assumption. }
    repeat straightline.
    call_with Hdbl. { ecancel_assumption. }
    repeat straightline.
    call_with Hdbl. { ecancel_assumption. }
    repeat straightline.
    eexists _, _, _, _; split; cycle 1; [ecancel_assumption|].
    eapply dbl3_model; [eassumption|eassumption|eassumption|eassumption].
  Qed.
End Proofs.

#[global] Existing Instances spec_of_ge_dbl3.

Print Assumptions ge_dbl3_ok.
Print Assumptions dbl3_model.
