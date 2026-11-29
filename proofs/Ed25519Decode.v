(** Jalon 4 : [ge_decode] (décodage d'un point, RFC 8032 §5.1.3) calcule [Ed25519.decode_point]. *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519 Ed25519Code.
From AizelinSBProofs Require Import Ed25519DecodeZ Ed25519Fe Ed25519PointZ Ed25519DecodeY Ed25519Recover.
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

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).

  (** Zone de travail [pT] : Y +0, X +40, travail de [ge_recover_x] à [pT + 80] (adresses écrites relativement à
      [pT + 80], comme dans la spécification de [ge_recover_x]), tampon de [ge_decode_y] +304. *)
  Instance spec_of_ge_decode : spec_of "ge_decode" :=
    fnspec! "ge_decode" (pR ps pC pT : bits 32) / (s : list byte) (R0 R1 R2 R3 Dc SQ T0 T1 S0 S1 S2 S3 : F)
        (b1 b2 bB : list byte) R ~> ok,
    { requires tr mem :=
        (FN pR R0 * FN (pR .+ 40) R1 * FN (pR .+ 80) R2 * FN (pR .+ 120) R3 * bytes ps s
         * FE pC Dc * FE (pC .+ 40) SQ * FN pT T0 * FN (pT .+ 40) T1
         * FN (pT .+ 80) S0 * FN (pT .+ 80 .+ 40) S1 * FN (pT .+ 80 .+ 80) S2 * FN (pT .+ 80 .+ 120) S3
         * bytes (pT .+ 80 .+ 160) b1 * bytes (pT .+ 80 .+ 192) b2 * bytes (pT .+ 304) bB * R)%sep mem /\
        List.length s = 32%nat /\ List.length b1 = 32%nat /\ List.length b2 = 32%nat /\ List.length bB = 32%nat /\
        is_d (u Dc) /\ is_sq (u SQ);
      ensures tr' mem' := tr' = tr /\ (u ok = 0 \/ u ok = 1) /\
        exists (X Y Z T T0' T1' S0' S1' S2' S3' : F) (b1' b2' bB' : list byte),
          (if u ok =? 1 then decode_point (List.map byte.unsigned s) = Some (uP X Y Z T)
           else decode_point (List.map byte.unsigned s) = None) /\
          (FE pR X * FE (pR .+ 40) Y * FE (pR .+ 80) Z * FE (pR .+ 120) T * bytes ps s
           * FE pC Dc * FE (pC .+ 40) SQ * FN pT T0' * FN (pT .+ 40) T1'
           * FN (pT .+ 80) S0' * FN (pT .+ 80 .+ 40) S1' * FN (pT .+ 80 .+ 80) S2' * FN (pT .+ 80 .+ 120) S3'
           * bytes (pT .+ 80 .+ 160) b1' * bytes (pT .+ 80 .+ 192) b2' * bytes (pT .+ 304) bB' * R)%sep mem' }.

  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.
  Local Hint Resolve fe_drop_bounds : ecancel_impl.
  Lemma fe_const1_val (Z0 : F) : u (fe_const1_gallina Z0) = 1.
  Proof. reflexivity. Qed.
  Ltac call_with H :=
    eapply WeakestPreconditionProperties.Proper_call; cycle -1;
      [ eapply H | .. ]; [ .. | intros ? ? ? ?].

  Lemma ge_decode_ok functions :
    map.get functions "ge_decode" = Some ge_decode ->
    spec_of_ge_decode_y functions -> spec_of_ge_recover_x functions ->
    spec_of_fe_copy1 functions -> spec_of_fe_const1 functions -> spec_of_fe_mul2 functions ->
    spec_of_ge_decode functions.
  Proof.
    intros Hf Hdy Hrx Hcp Hc1 Hm2.
    intros pR ps pC pT s R0 R1 R2 R3 Dc SQ T0 T1 S0 S1 S2 S3 b1 b2 bB R tr mem (Hm & Hs & Hl1 & Hl2 & HlB & Hd & Hsq).
    eapply start_func; [exact Hf|]. cbv match beta delta [WeakestPrecondition.func ge_decode].
    repeat straightline.
    call_with Hdy. { split; [ecancel_assumption|]. split; assumption. }
    repeat straightline.
    assert (Hsg : u x0 = 0 \/ u x0 = 1).
    { rewrite H1. pose proof (le_to_Z_bound _ (bytes_range s)) as Hb. rewrite List.length_map, Hs in Hb.
      change (2 ^ (8 * Z.of_nat 32)) with (2 ^ 256) in Hb.
      revert Hb. generalize (le_to_Z (List.map byte.unsigned s)) as n. intros n Hb. clear - Hb.
      assert (Hp : 0 < 2 ^ 255) by (apply Z.pow_pos_nonneg; lia).
      assert (Hq : 0 <= n / 2 ^ 255 < 2).
      { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; [exact Hp|]].
        change (2 ^ 256) with (2 ^ 255 * 2) in Hb. lia. }
      lia. }
    call_with Hrx. { split; [ecancel_assumption|]. repeat split; assumption. }
    repeat straightline.
    call_with Hcp. { ecancel_assumption. }
    repeat straightline.
    call_with Hcp. { ecancel_assumption. }
    repeat straightline.
    call_with Hc1. { ecancel_assumption. }
    repeat straightline.
    call_with Hm2. { ecancel_assumption. }
    repeat straightline.
    pose proof (decode_final (List.map byte.unsigned s) (u x1) (u x0) (u x) (u x3) (u x4) (bytes_range s)
      ltac:(rewrite List.length_map; exact Hs) H4 H1 H2 H3 H7 H8) as [Hok01 Hres].
    subst ok. rewrite bit_word_and. split; [exact Hok01|].
    exists (fe_copy1_gallina x4 R0), (fe_copy1_gallina x1 R1), (fe_const1_gallina R2), (fe_mul2_gallina x4 x1 R3),
      x1, x4, x5, x6, x7, x8, x9, x10, x2.
    split.
    { destruct (Z.land (u x) (u x3) =? 1); [|exact Hres]. rewrite Hres. unfold uP.
      rewrite fe_copy1_val, fe_copy1_val, fe_const1_val, fe_mul2_val. reflexivity. }
    ecancel_assumption.
  Qed.
End Proofs.

#[global] Existing Instances spec_of_ge_decode.
