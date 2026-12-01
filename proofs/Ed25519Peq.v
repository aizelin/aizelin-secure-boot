(** Jalon 5.2 : [ge_peq] ([src/verify/Verify5Code.v]) calcule [Ed25519.peq] (égalité projective, RFC 8032 §5.1.4). *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519 Ed25519Code Sc25519Code Verify5Code.
From AizelinSBProofs Require Import Field25519Bridge Field25519Codec Ed25519Calls Ed25519DecodeZ Bytes
  Ed25519Fe Ed25519PointZ Ed25519Recover.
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

Lemma and01 (a b : bits 32) : (u a = 0 \/ u a = 1) -> (u b = 0 \/ u b = 1) ->
  (u (Zmod.and a b) = 0 \/ u (Zmod.and a b) = 1) /\ (u (Zmod.and a b) = 1 <-> u a = 1 /\ u b = 1).
Proof.
  intros Ha Hb. rewrite bits.unsigned_and.
  destruct Ha as [Ha|Ha]; rewrite Ha; destruct Hb as [Hb|Hb]; rewrite Hb; cbn; split; try (left; reflexivity); try (right; reflexivity);
    split; intros H; try discriminate; try (destruct H as [H _]; discriminate); try (destruct H as [_ H]; discriminate); try (split; reflexivity); try reflexivity.
Qed.

(** Partie pure de [ge_peq_ok]. *)
Lemma peq_core (X1 Y1 Z1 T1 X2 Y2 Z2 T2 : F) (e1 e2 ok : bits 32) (ba bb bc bd : list byte) :
  (u e1 = 0 \/ u e1 = 1) -> (u e2 = 0 \/ u e2 = 1) -> u ok = Z.land (u e1) (u e2) ->
  (u e1 = 1 <-> ba = bb) -> (u e2 = 1 <-> bc = bd) ->
  List.map byte.unsigned ba = Z_to_le (fmul (u X1) (u Z2)) 32 -> List.map byte.unsigned bb = Z_to_le (fmul (u X2) (u Z1)) 32 ->
  List.map byte.unsigned bc = Z_to_le (fmul (u Y1) (u Z2)) 32 -> List.map byte.unsigned bd = Z_to_le (fmul (u Y2) (u Z1)) 32 ->
  (u ok = 0 \/ u ok = 1) /\ (u ok = 1 <-> peq (uP X1 Y1 Z1 T1) (uP X2 Y2 Z2 T2) = true).
Proof.
  intros H1 H2 Hok Hi1 Hi2 Hba Hbb Hbc Hbd.
  assert (Ho : u (Zmod.and e1 e2) = Z.land (u e1) (u e2)) by apply bits.unsigned_and.
  destruct (and01 e1 e2 H1 H2) as [Hok01 Hokiff].
  assert (Hokeq : u ok = u (Zmod.and e1 e2)) by (rewrite Hok, Ho; reflexivity).
  split; [rewrite Hokeq; exact Hok01|].
  rewrite Hokeq, Hokiff, Hi1, Hi2.
  rewrite (bytes_eq_val ba bb _ _ (fmul_range _ _) (fmul_range _ _) Hba Hbb).
  rewrite (bytes_eq_val bc bd _ _ (fmul_range _ _) (fmul_range _ _) Hbc Hbd).
  cbv [peq uP]. rewrite Bool.andb_true_iff, !Z.eqb_eq. reflexivity.
Qed.

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).

  Instance spec_of_ge_peq : spec_of "ge_peq" :=
    fnspec! "ge_peq" (pP pQ pW : bits 32) / (X1 Y1 Z1 T1 X2 Y2 Z2 T2 W0 W1 : F) (b1 b2 : list byte) R ~> ok,
    { requires tr mem :=
        (FE pP X1 * FE (pP .+ 40) Y1 * FE (pP .+ 80) Z1 * FE (pP .+ 120) T1
         * FE pQ X2 * FE (pQ .+ 40) Y2 * FE (pQ .+ 80) Z2 * FE (pQ .+ 120) T2
         * FN pW W0 * FN (pW .+ 40) W1 * bytes (pW .+ 80) b1 * bytes (pW .+ 112) b2 * R)%sep mem /\
        List.length b1 = 32%nat /\ List.length b2 = 32%nat;
      ensures tr' mem' := tr' = tr /\ (u ok = 0 \/ u ok = 1) /\
        (u ok = 1 <-> peq (uP X1 Y1 Z1 T1) (uP X2 Y2 Z2 T2) = true) /\
        exists (W0' W1' : F) (b1' b2' : list byte), List.length b1' = 32%nat /\ List.length b2' = 32%nat /\
          (FE pP X1 * FE (pP .+ 40) Y1 * FE (pP .+ 80) Z1 * FE (pP .+ 120) T1
           * FE pQ X2 * FE (pQ .+ 40) Y2 * FE (pQ .+ 80) Z2 * FE (pQ .+ 120) T2
           * FE pW W0' * FE (pW .+ 40) W1' * bytes (pW .+ 80) b1' * bytes (pW .+ 112) b2' * R)%sep mem' }.

  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.
  Ltac call_with H :=
    eapply WeakestPreconditionProperties.Proper_call; cycle -1;
      [ eapply H | .. ]; [ .. | intros ? ? ? ?].

  Lemma ge_peq_ok functions :
    map.get functions "ge_peq" = Some ge_peq ->
    spec_of_fe_mul2 functions ->
    map.get functions "fe25519_to_bytes" = Some fe25519_to_bytes ->
    spec_of_bytes_eq functions ->
    spec_of_ge_peq functions.
  Proof.
    intros Hf Hm2 Htb Heq.
    intros pP pQ pW X1 Y1 Z1 T1 X2 Y2 Z2 T2 W0 W1 b1 b2 R tr mem (Hm & Hl1 & Hl2).
    eapply start_func; [exact Hf|]. cbv match beta delta [WeakestPrecondition.func ge_peq].
    repeat straightline.
    call_with Hm2. { ecancel_assumption. }
    repeat straightline.
    call_with Hm2. { ecancel_assumption. }
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [| eapply (call_to_bytes functions Htb); [ecancel_assumption | exact Hl1] ].
    intros ? ? ? (-> & -> & ba & Hba & Hlba & Hma).
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [| eapply (call_to_bytes functions Htb); [ecancel_assumption | exact Hl2] ].
    intros ? ? ? (-> & -> & bb & Hbb & Hlbb & Hmb).
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [| eapply Heq ].
    2: { split; [ecancel_assumption|]. split; [ecancel_assumption|]. rewrite Hlba, Hlbb. split; reflexivity. }
    intros ? ? ? (e1 & -> & -> & -> & He101 & He1iff).
    repeat straightline.
    call_with Hm2. { ecancel_assumption. }
    repeat straightline.
    call_with Hm2. { ecancel_assumption. }
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [| eapply (call_to_bytes functions Htb); [ecancel_assumption | exact Hlba] ].
    intros ? ? ? (-> & -> & bc & Hbc & Hlbc & Hmc).
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [| eapply (call_to_bytes functions Htb); [ecancel_assumption | exact Hlbb] ].
    intros ? ? ? (-> & -> & bd & Hbd & Hlbd & Hmd).
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call; [| eapply Heq ].
    2: { split; [ecancel_assumption|]. split; [ecancel_assumption|]. rewrite Hlbc, Hlbd. split; reflexivity. }
    intros ? ? ? (e2 & -> & -> & -> & He201 & He2iff).
    repeat straightline.
    rewrite !fe_mul2_val in *.
    assert (Hokdef : u ok = Z.land (u e1) (u e2)) by (subst ok; apply bits.unsigned_and).
    destruct (peq_core X1 Y1 Z1 T1 X2 Y2 Z2 T2 e1 e2 ok ba bb bc bd He101 He201 Hokdef He1iff He2iff Hba Hbb Hbc Hbd)
      as [Hok01 Hokiff].
    split; [exact Hok01|]. split; [exact Hokiff|].
    eexists _, _, bc, bd. split; [exact Hlbc|]. split; [exact Hlbd|]. ecancel_assumption.
  Qed.
End Proofs.

#[global] Existing Instances spec_of_ge_peq.

Print Assumptions ge_peq_ok.
Print Assumptions peq_core.
