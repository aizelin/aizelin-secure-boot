(** Jalon 5.4 : [sha512_ok] (jalon 2, sémantique à fuites) donne la spécification sans fuite [spec_of_sha512_plain] utilisée par
    [vf_hash_ok] : pont [LeakToPlain] ; le programme de SHA-512 (16 fonctions) n'a ni [stackalloc] ni [interact] (vérifié par calcul). *)
From Stdlib Require Import ZArith List String.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
Require Import coqutil.Macros.WithBaseName.
From AizelinSB Require Sha512Main.
From AizelinSB Require Import Sha512Code.
From AizelinSBProofs Require Import LeakToPlain Ed25519VfHash.
Import ListNotations.
Local Open Scope string_scope.

Definition sha_fs : list (string * Syntax.func) :=
  &[,add64; bsig0; bsig1; ssig0; ssig1; be32; put_be32; blk_step; sched_step; round_step; copy_step; fold_step; compress;
     pad_step; copy_out; sha512].

Lemma sha_fs_check : forallb (fun p => nsfreeb (List.map fst sha_fs) (snd (snd p))) sha_fs = true.
Proof. vm_compute. reflexivity. Qed.

Section Bridge.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Context {pick_sp : LeakageSemantics.PickSp}.

  Lemma sha512_plain_of_leak functions
    (Hsub : forall f x, In (f, x) sha_fs -> map.get functions f = Some x) :
    Sha512Main.spec_of_sha512 functions -> spec_of_sha512_plain functions.
  Proof.
    intros Hl.
    unfold spec_of_sha512_plain.
    intros msg len out wp sp kp hp tmp bs ob tb ws ss ks hs R tr mem0 Hpre.
    pose proof (Hl msg len out wp sp kp hp tmp bs ob tb ws ss ks hs R nil tr mem0 Hpre) as H.
    eapply Semantics.weaken_call.
    - eapply (leak_call_to_plain functions (fun g => In g (List.map fst sha_fs))
                (nsfree_env_of_list sha_fs functions Hsub sha_fs_check)).
      + vm_compute. tauto.
      + exact H.
    - cbv beta. intros tr' m' rets (k' & Hr & HT & _ & Hrest). exact (conj Hr (conj HT Hrest)).
  Qed.
End Bridge.

Print Assumptions sha512_plain_of_leak.
