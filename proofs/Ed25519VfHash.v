(** Jalon 5.3 : [vf_hash] ([src/verify/Verify5Code.v]) : k := SHA-512(tampon) mod ℓ (huit mots à [pW + 32]).
    La spécification de [sha512] est reprise ici sans la trace de fuite (celle de [Sha512Main.v] est en sémantique à fuites) :
    [spec_of_sha512_plain] est une hypothèse de [vf_hash_ok], à relier à [Sha512Main.sha512_ok]. *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519 Sc25519Code Verify5Code.
From AizelinSB Require Sha512 Sha512Mem Sha512Sched.
From AizelinSBProofs Require Import Sc25519 Ed25519ScCheck Ed25519VerifyMem Ed25519VerifyPure.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Notation u := Zmod.unsigned.
Local Notation mz := (List.map byte.unsigned).
Local Notation bytes p bs := (array ptsto (bits.of_Z 32 1) p bs).

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).
  Local Notation parr := Sha512Mem.parr.

  Instance spec_of_sha512_plain : spec_of "sha512" :=
    fnspec! "sha512" (msg len out wp sp kp hp tmp : bits 32) / (bs ob tb : list byte)
        (ws ss ks hs : list (bits 32 * bits 32)) R,
    { requires tr mem :=
        (bytes msg bs * bytes out ob * parr wp ws * parr sp ss * parr kp ks * parr hp hs * bytes tmp tb * R)%sep mem /\
        u len = Z.of_nat (List.length bs) /\ List.length ob = 64%nat /\ List.length ws = 80%nat /\
        List.length ss = 8%nat /\ List.length ks = 80%nat /\ List.length hs = 8%nat /\ List.length tb = 256%nat /\
        Sha512Sched.vals ks = Sha512.K;
      ensures tr' mem' := tr' = tr /\
        exists ob' ws' ss' hs' tb',
          (bytes msg bs * bytes out ob' * parr wp ws' * parr sp ss' * parr kp ks * parr hp hs' * bytes tmp tb' * R)%sep mem' /\
          mz ob' = Sha512.sha512 (mz bs) }.

  Instance spec_of_vf_hash : spec_of "vf_hash" :=
    fnspec! "vf_hash" (pbuf len pW : bits 32) / (bs ob tb : list byte) (ws ss ks hs : list (bits 32 * bits 32))
        (k0 k1 k2 k3 k4 k5 k6 k7 : bits 32) R,
    { requires tr mem :=
        (bytes pbuf bs * bytes (pW .+ 2928) ob * parr (pW .+ 1264) ws * parr (pW .+ 1904) ss * parr (pW .+ 1968) ks
         * parr (pW .+ 2608) hs * bytes (pW .+ 2672) tb * S8 (pW .+ 32) k0 k1 k2 k3 k4 k5 k6 k7 * R)%sep mem /\
        u len = Z.of_nat (List.length bs) /\ List.length ob = 64%nat /\ List.length ws = 80%nat /\
        List.length ss = 8%nat /\ List.length ks = 80%nat /\ List.length hs = 8%nat /\ List.length tb = 256%nat /\
        Sha512Sched.vals ks = Sha512.K;
      ensures tr' mem' := tr' = tr /\
        exists ob' ws' ss' hs' tb' (s0 s1 s2 s3 s4 s5 s6 s7 : bits 32),
          valw [s0; s1; s2; s3; s4; s5; s6; s7] = le_to_Z (Sha512.sha512 (mz bs)) mod Ed25519.L /\
          (bytes pbuf bs * bytes (pW .+ 2928) ob' * parr (pW .+ 1264) ws' * parr (pW .+ 1904) ss' * parr (pW .+ 1968) ks
           * parr (pW .+ 2608) hs' * bytes (pW .+ 2672) tb' * S8 (pW .+ 32) s0 s1 s2 s3 s4 s5 s6 s7 * R)%sep mem' }.

  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.
  Ltac call_as H tr1 m1 rets Hp :=
    eapply WeakestPreconditionProperties.Proper_call; cycle -1;
      [ eapply H | .. ]; [ .. | intros tr1 m1 rets Hp].
  Ltac unlet := repeat match goal with x := _ |- _ => subst x end.

  Lemma vf_hash_ok functions :
    map.get functions "vf_hash" = Some vf_hash ->
    spec_of_sha512_plain functions -> spec_of_sc_reduce functions -> spec_of_vf_hash functions.
  Proof.
    intros Hf Hsha Hred.
    intros pbuf len pW bs ob tb ws ss ks hs k0 k1 k2 k3 k4 k5 k6 k7 R tr mem (Hm & Hlen & Hob & Hws & Hss & Hks & Hhs & Htb & Hv).
    eapply start_func; [exact Hf|]. cbv match beta delta [WeakestPrecondition.func vf_hash].
    repeat straightline.
    call_as Hsha tr1 m1 rets1 Hp1.
    { split; [ecancel_assumption|]. repeat (split; [assumption|]). assumption. }
    destruct Hp1 as (-> & -> & ob1 & ws1 & ss1 & hs1 & tb1 & Hm1 & Hdig).
    assert (Hob1 : List.length ob1 = 64%nat).
    { rewrite <- (length_map byte.unsigned ob1), Hdig, length_sha512. reflexivity. }
    repeat straightline.
    unfold S8 in Hm1.
    call_as Hred tr2 m2 rets2 Hp2.
    { split; [ecancel_assumption|]. unlet. rewrite Zmod.unsigned_of_Z, Hob1.
      split; first [reflexivity | (vm_compute; reflexivity)]. }
    destruct Hp2 as (-> & -> & s0 & s1 & s2 & s3 & s4 & s5 & s6 & s7 & Hval & Hm2).
    repeat straightline.
    eexists ob1, ws1, ss1, hs1, tb1, s0, s1, s2, s3, s4, s5, s6, s7. split.
    - rewrite Hval, <- le_to_Z_le_combine, Hdig. reflexivity.
    - unfold S8. ecancel_assumption.
  Qed.
End Proofs.

#[global] Existing Instances spec_of_vf_hash.

Print Assumptions vf_hash_ok.
