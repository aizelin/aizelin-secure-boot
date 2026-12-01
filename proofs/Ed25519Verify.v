(** Jalon 5.3 : [ed25519_verify] ([src/verify/Verify5Code.v]) : correction fonctionnelle contre [Ed25519.verify] (RFC 8032 §5.1.7,
    équation avec cofacteur). Tampon R ‖ A ‖ M de [len] octets à [pbuf], S (32 octets) à [pS], constantes à [pC], travail à [pW]
    (3 328 octets, plan mémoire dans [Verify5Code.v]). La fonction rend 1 si et seulement si la signature est valide.
    Les sous-fonctions sont prises par leurs spécifications ([spec_of_vf_*], [spec_of_sc_check], [spec_of_ge_peq]). *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519 Ed25519Code Sc25519Code Verify5Code.
From AizelinSB Require Sha512 Sha512Mem Sha512Sched.
From AizelinSBProofs Require Import Sc25519 Ed25519Point Ed25519PointZ Ed25519Fe Ed25519ScCheck Ed25519VerifyMem Ed25519VerifyPure
  Ed25519VfLeft Ed25519VfRight Ed25519VfHash Ed25519VfDecode Ed25519Peq.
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
Local Notation mz := (List.map byte.unsigned).
Local Notation bytes p bs := (array ptsto (bits.of_Z 32 1) p bs).

Lemma S8_unfold p r0 r1 r2 r3 r4 r5 r6 r7 :
  Lift1Prop.iff1 (S8 p r0 r1 r2 r3 r4 r5 r6 r7)
    (scalar32 p r0 * scalar32 (Zmod.add p (bits.of_Z 32 4)) r1 * scalar32 (Zmod.add p (bits.of_Z 32 8)) r2
     * scalar32 (Zmod.add p (bits.of_Z 32 12)) r3 * scalar32 (Zmod.add p (bits.of_Z 32 16)) r4
     * scalar32 (Zmod.add p (bits.of_Z 32 20)) r5 * scalar32 (Zmod.add p (bits.of_Z 32 24)) r6
     * scalar32 (Zmod.add p (bits.of_Z 32 28)) r7)%sep.
Proof. intros m. unfold S8. reflexivity. Qed.

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).
  Local Notation parr := Sha512Mem.parr.

  Instance spec_of_ed25519_verify : spec_of "ed25519_verify" :=
    fnspec! "ed25519_verify" (pbuf len pS pC pW : bits 32) /
        (a0 a1 a2 a3 a4 a5 a6 a7 k0 k1 k2 k3 k4 k5 k6 k7 : bits 32)
        (Dc SQ BX BY BZ BT BK LX LY LZ LT RX RY RZ RT C0 C1 C2 C3 C4 AX AY AZ AT AK : F)
        (T0 T1 S0 S1 S2 S3 U0 U1 V0 V1 V2 V3 W0 W1 : F)
        (b1 b2 bB c1 c2 cB p1 p2 tb ob Rb Ab Mb Sb : list byte)
        (ws ss ks hs : list (bits 32 * bits 32)) R ~> ok,
    { requires tr mem :=
        (bytes pbuf (Rb ++ Ab ++ Mb) * bytes pS Sb * Cst pC Dc SQ BX BY BZ BT BK
         * S8 pW a0 a1 a2 a3 a4 a5 a6 a7 * S8 (pW .+ 32) k0 k1 k2 k3 k4 k5 k6 k7
         * PtN (pW .+ 64) LX LY LZ LT * PtN (pW .+ 224) RX RY RZ RT
         * CbN (pW .+ 384) C0 C1 C2 C3 C4 * CbN (pW .+ 584) AX AY AZ AT AK
         * DecW (pW .+ 784) T0 T1 S0 S1 S2 S3 b1 b2 bB * PeqW (pW .+ 1120) W0 W1 p1 p2
         * parr (pW .+ 1264) ws * parr (pW .+ 1904) ss * parr (pW .+ 1968) ks * parr (pW .+ 2608) hs
         * bytes (pW .+ 2672) tb * bytes (pW .+ 2928) ob
         * DecW (pW .+ 2992) U0 U1 V0 V1 V2 V3 c1 c2 cB * R)%sep mem /\
        List.length Rb = 32%nat /\ List.length Ab = 32%nat /\ List.length Sb = 32%nat /\
        u len = Z.of_nat (List.length (Rb ++ Ab ++ Mb)) /\
        List.length b1 = 32%nat /\ List.length b2 = 32%nat /\ List.length bB = 32%nat /\
        List.length c1 = 32%nat /\ List.length c2 = 32%nat /\ List.length cB = 32%nat /\
        List.length p1 = 32%nat /\ List.length p2 = 32%nat /\
        List.length ob = 64%nat /\ List.length ws = 80%nat /\ List.length ss = 8%nat /\
        List.length ks = 80%nat /\ List.length hs = 8%nat /\ List.length tb = 256%nat /\
        Sha512Sched.vals ks = Sha512.K /\
        u Dc = d /\ u SQ = sqrt_m1 /\ uP BX BY BZ BT = Ed25519.B /\ BK = ((BT + BT) * Dc)%Zmod;
      ensures tr' mem' := tr' = tr /\ (u ok = 0 \/ u ok = 1) /\
        (u ok = 1 <-> Ed25519.verify (mz Ab) (mz Mb) (mz Rb ++ mz Sb) = true) /\
        exists Rw, (bytes pbuf (Rb ++ Ab ++ Mb) * bytes pS Sb * Cst pC Dc SQ BX BY BZ BT BK * Rw * R)%sep mem' }.

  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.
  Local Hint Resolve fe_drop_bounds : ecancel_impl.
  Ltac call_as H tr1 m1 rets Hp :=
    eapply WeakestPreconditionProperties.Proper_call; cycle -1;
      [ eapply H | .. ]; [ .. | intros tr1 m1 rets Hp].

  Lemma ed25519_verify_ok functions :
    map.get functions "ed25519_verify" = Some ed25519_verify ->
    spec_of_sc_check functions -> spec_of_vf_decode functions -> spec_of_vf_hash functions ->
    spec_of_vf_right functions -> spec_of_vf_left functions -> spec_of_ge_peq functions ->
    spec_of_ed25519_verify functions.
  Proof.
    intros Hf Hsc Hdc Hh Hr Hl Hp.
    intros pbuf len pS pC pW a0 a1 a2 a3 a4 a5 a6 a7 k0 k1 k2 k3 k4 k5 k6 k7
      Dc SQ BX BY BZ BT BK LX LY LZ LT RX RY RZ RT C0 C1 C2 C3 C4 AX AY AZ AT AK
      T0 T1 S0 S1 S2 S3 U0 U1 V0 V1 V2 V3 W0 W1 b1 b2 bB c1 c2 cB p1 p2 tb ob Rb Ab Mb Sb ws ss ks hs R tr mem
      (Hm & HRb & HAb & HSb & Hlen & Hb1 & Hb2 & HbB & Hc1 & Hc2 & HcB & Hlp1 & Hlp2 & Hob & Hws & Hss & Hks & Hhs & Htb & Hvk
       & Hd & Hsq & HB & HBK).
    eapply start_func; [exact Hf|]. cbv match beta delta [WeakestPrecondition.func ed25519_verify].
    repeat straightline.
    (* sc_check *)
    seprewrite_in (S8_unfold pW a0 a1 a2 a3 a4 a5 a6 a7) Hm.
    call_as Hsc tr1 m1 rets1 Hp1.
    { split; [ecancel_assumption|exact HSb]. }
    destruct Hp1 as (okS' & -> & -> & HoS & HiS & s0 & s1 & s2 & s3 & s4 & s5 & s6 & s7 & Hm1).
    seprewrite_in (iff1_sym (S8_unfold pW s0 s1 s2 s3 s4 s5 s6 s7)) Hm1.
    repeat straightline.
    (* vf_decode *)
    call_as Hdc tr2 m2 rets2 Hp2.
    { split; [ecancel_assumption|]. repeat split; assumption. }
    destruct Hp2 as (okD' & -> & -> & HoD & A0 & A1 & A2 & A3 & A4 & D0 & D1 & D2 & D3 & T0' & T1' & S0' & S1' & S2' & S3'
      & U0' & U1' & V0' & V1' & V2' & V3' & b1' & b2' & bB' & c1' & c2' & cB' & HD & HA4 & Hm2).
    repeat straightline.
    (* vf_hash *)
    call_as Hh tr3 m3 rets3 Hp3.
    { split; [ecancel_assumption|]. repeat split; assumption. }
    destruct Hp3 as (-> & -> & ob' & ws' & ss' & hs' & tb' & t0 & t1 & t2 & t3 & t4 & t5 & t6 & t7 & Hk & Hm3).
    repeat straightline.
    (* vf_right *)
    call_as Hr tr4 m4 rets4 Hp4.
    { split; [ecancel_assumption|]. split; [exact Hd|first [exact HA4 | reflexivity]]. }
    destruct Hp4 as (-> & -> & Q0 & Q1 & Q2 & Q3 & E0 & E1 & E2 & E3 & E4 & HQ & Hm4).
    repeat straightline.
    (* vf_left *)
    call_as Hl tr5 m5 rets5 Hp5.
    { split; [ecancel_assumption|]. repeat split; assumption. }
    destruct Hp5 as (-> & -> & M0 & M1 & M2 & M3 & HM & Hm5).
    repeat straightline.
    (* ge_peq *)
    cbv [PtE PeqW] in Hm5.
    call_as Hp tr6 m6 rets6 Hp6.
    { split; [ecancel_assumption|]. split; assumption. }
    destruct Hp6 as (e & -> & -> & HoE & HiE & W0' & W1' & q1 & q2 & Hq1 & Hq2 & Hm6).
    repeat straightline.
    assert (Hokdef : u ok = Z.land (Z.land (u okS') (u okD')) (u e)) by (subst ok; rewrite !bits.unsigned_and; reflexivity).
    rewrite !List.map_app in Hk.
    destruct (verify_core Rb Ab Mb Sb okS' okD' e ok (uP D0 D1 D2 D3) (uP A0 A1 A2 A3) (uP M0 M1 M2 M3) (uP Q0 Q1 Q2 Q3)
                (valw [t0; t1; t2; t3; t4; t5; t6; t7]) HRb HAb HSb HoS HiS HoD HD Hk HM HQ HoE HiE Hokdef) as [Hok Hiff].
    split; [exact Hok|]. split; [exact Hiff|].
    eexists. ecancel_assumption.
  Qed.
End Proofs.

Print Assumptions ed25519_verify_ok.
