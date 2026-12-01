(** Jalon 5.4 : théorème de correction de [ed25519_verify] avec SHA-512 relié à [Sha512Main.sha512_ok] (jalon 2, sémantique à fuites).
    Hypothèses restantes : la table [functions] contient le code ([ed25519_verify], [vf_hash], les 16 fonctions de SHA-512) et les
    spécifications des sous-fonctions du jalon 4 / 5 (leurs lemmes [_ok], chacun conditionnel à ses propres appelés) ;
    [Sha512Main.spec_of_sha512] est le résultat de [Sha512Main.sha512_ok]. *)
From Stdlib Require Import ZArith List String.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519 Sc25519Code Verify5Code.
From AizelinSB Require Sha512Main.
From AizelinSBProofs Require Import Sc25519 Ed25519ScCheck Ed25519VerifyMem Ed25519VerifyPure Ed25519VfLeft Ed25519VfRight
  Ed25519VfHash Ed25519VfDecode Ed25519Peq Ed25519Verify Ed25519Sha512Bridge.
Import ListNotations.
Local Open Scope string_scope.

Section Final.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Context {pick_sp : LeakageSemantics.PickSp}.

  Theorem ed25519_verify_correct functions :
    map.get functions "ed25519_verify" = Some ed25519_verify ->
    map.get functions "vf_hash" = Some vf_hash ->
    (forall f x, In (f, x) sha_fs -> map.get functions f = Some x) ->
    Sha512Main.spec_of_sha512 functions -> spec_of_sc_reduce functions ->
    spec_of_sc_check functions -> spec_of_vf_decode functions ->
    spec_of_vf_right functions -> spec_of_vf_left functions -> spec_of_ge_peq functions ->
    spec_of_ed25519_verify functions.
  Proof.
    intros Hf Hvh Hsub Hsha Hred Hsc Hdc Hr Hl Hp.
    eapply ed25519_verify_ok; try assumption.
    eapply vf_hash_ok; [exact Hvh | | exact Hred].
    eapply sha512_plain_of_leak; eassumption.
  Qed.
End Final.

Print Assumptions ed25519_verify_correct.
