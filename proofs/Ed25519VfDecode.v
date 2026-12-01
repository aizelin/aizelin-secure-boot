(** Jalon 5.3 : [vf_decode] ([src/verify/Verify5Code.v]) : décode A (mis en cache) et R depuis le tampon R ‖ A ‖ M.
    Deux zones de travail de [ge_decode] : sa spécification ne garantit pas la longueur des tampons rendus. *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519 Ed25519Code Verify5Code.
From AizelinSBProofs Require Import Ed25519Point Ed25519PointZ Ed25519Fe Ed25519Decode Ed25519ScCheck Ed25519VerifyMem.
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

(** Deux décodages : drapeau = et logique des deux drapeaux. *)
Lemma decode_combine (okA okR ok : bits 32) (oa orr : option point) (PA PR : point) :
  (u okA = 0 \/ u okA = 1) -> (u okR = 0 \/ u okR = 1) ->
  (if u okA =? 1 then oa = Some PA else oa = None) -> (if u okR =? 1 then orr = Some PR else orr = None) ->
  u ok = Z.land (u okA) (u okR) ->
  (u ok = 0 \/ u ok = 1) /\ (if u ok =? 1 then orr = Some PR /\ oa = Some PA else orr = None \/ oa = None).
Proof.
  intros HA HR HdA HdR Hok.
  destruct HA as [E|E]; rewrite E in HdA, Hok; destruct HR as [E'|E']; rewrite E' in HdR, Hok;
    cbn in HdA, HdR; rewrite Hok; cbn; tauto.
Qed.

Lemma split_bytes (p : bits 32) (xs ys : list byte) :
  List.length xs = 32%nat ->
  Lift1Prop.iff1 (array ptsto (bits.of_Z 32 1) p (xs ++ ys)) (sep (array ptsto (bits.of_Z 32 1) p xs) (array ptsto (bits.of_Z 32 1) (Zmod.add p (bits.of_Z 32 32)) ys)).
Proof.
  intros H. symmetry. apply (merge_step p xs ys 32); [rewrite H; reflexivity|lia].
Qed.

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).

  Instance spec_of_vf_decode : spec_of "vf_decode" :=
    fnspec! "vf_decode" (pbuf pC pW : bits 32) /
        (Dc SQ BX BY BZ BT BK AX AY AZ AT AK RX RY RZ RT T0 T1 S0 S1 S2 S3 U0 U1 V0 V1 V2 V3 : F)
        (b1 b2 bB c1 c2 cB Rb Ab Mb : list byte) R ~> ok,
    { requires tr mem :=
        (bytes pbuf (Rb ++ Ab ++ Mb) * Cst pC Dc SQ BX BY BZ BT BK * CbN (pW .+ 584) AX AY AZ AT AK
         * PtN (pW .+ 224) RX RY RZ RT * DecW (pW .+ 784) T0 T1 S0 S1 S2 S3 b1 b2 bB
         * DecW (pW .+ 2992) U0 U1 V0 V1 V2 V3 c1 c2 cB * R)%sep mem /\
        List.length Rb = 32%nat /\ List.length Ab = 32%nat /\ List.length b1 = 32%nat /\ List.length b2 = 32%nat /\
        List.length bB = 32%nat /\ List.length c1 = 32%nat /\ List.length c2 = 32%nat /\ List.length cB = 32%nat /\
        u Dc = d /\ u SQ = sqrt_m1;
      ensures tr' mem' := tr' = tr /\ (u ok = 0 \/ u ok = 1) /\
        exists A0 A1 A2 A3 A4 R0 R1 R2 R3 T0' T1' S0' S1' S2' S3' U0' U1' V0' V1' V2' V3' : F,
        exists b1' b2' bB' c1' c2' cB' : list byte,
          (if u ok =? 1 then decode_point (mz Rb) = Some (uP R0 R1 R2 R3) /\ decode_point (mz Ab) = Some (uP A0 A1 A2 A3)
           else decode_point (mz Rb) = None \/ decode_point (mz Ab) = None) /\
          A4 = ((A3 + A3) * Dc)%Zmod /\
          (bytes pbuf (Rb ++ Ab ++ Mb) * Cst pC Dc SQ BX BY BZ BT BK * CbE (pW .+ 584) A0 A1 A2 A3 A4
           * PtE (pW .+ 224) R0 R1 R2 R3 * DecW (pW .+ 784) T0' T1' S0' S1' S2' S3' b1' b2' bB'
           * DecW (pW .+ 2992) U0' U1' V0' V1' V2' V3' c1' c2' cB' * R)%sep mem' }.

  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.
  Local Hint Resolve fe_drop_bounds : ecancel_impl.
  Ltac call_as H tr1 m1 rets Hp :=
    eapply WeakestPreconditionProperties.Proper_call; cycle -1;
      [ eapply H | .. ]; [ .. | intros tr1 m1 rets Hp].

  Lemma vf_decode_ok functions :
    map.get functions "vf_decode" = Some vf_decode ->
    spec_of_ge_decode functions -> spec_of_fe_const0 functions -> spec_of_ge_cache functions ->
    spec_of_vf_decode functions.
  Proof.
    intros Hf Hdec Hc0 Hca.
    intros pbuf pC pW Dc SQ BX BY BZ BT BK AX AY AZ AT AK RX RY RZ RT T0 T1 S0 S1 S2 S3 U0 U1 V0 V1 V2 V3
      b1 b2 bB c1 c2 cB Rb Ab Mb R tr mem (Hm & HRb & HAb & Hb1 & Hb2 & HbB & Hc1 & Hc2 & HcB & Hd & Hsq).
    eapply start_func; [exact Hf|]. cbv match beta delta [WeakestPrecondition.func vf_decode].
    repeat straightline.
    seprewrite_in (split_bytes pbuf Rb (Ab ++ Mb) HRb) Hm.
    seprewrite_in (split_bytes (pbuf .+ 32) Ab Mb HAb) Hm.
    cbv [Cst CbN CbE PtN PtE DecW] in Hm.
    call_as Hdec tr1 m1 rets1 Hp1.
    { split; [ecancel_assumption|]. split; [exact HAb|]. split; [exact Hb1|]. split; [exact Hb2|]. split; [exact HbB|].
      split; [exact Hd|exact Hsq]. }
    destruct Hp1 as (okA' & -> & -> & Hok1 & XA & YA & ZA & TA & T0a & T1a & S0a & S1a & S2a & S3a & b1a & b2a & bBa & Hd1 & Hm1).
    repeat straightline.
    call_as Hc0 tr2 m2 rets2 Hp2. { ecancel_assumption. }
    destruct Hp2 as (-> & -> & Hm2).
    repeat straightline.
    call_as Hca tr3 m3 rets3 Hp3. { ecancel_assumption. }
    destruct Hp3 as (-> & -> & Hm3).
    repeat straightline.
    call_as Hdec tr4 m4 rets4 Hp4.
    { split; [ecancel_assumption|]. split; [exact HRb|]. split; [exact Hc1|]. split; [exact Hc2|]. split; [exact HcB|].
      split; [exact Hd|exact Hsq]. }
    destruct Hp4 as (okR' & -> & -> & Hok2 & XR & YR & ZR & TR & U0a & U1a & V0a & V1a & V2a & V3a & c1a & c2a & cBa & Hd2 & Hm4).
    repeat straightline.
    assert (Hokdef : u ok = Z.land (u okA') (u okR')) by (subst ok; apply bits.unsigned_and).
    destruct (decode_combine okA' okR' ok _ _ (uP XA YA ZA TA) (uP XR YR ZR TR) Hok1 Hok2 Hd1 Hd2 Hokdef) as [Hok Hdd].
    split; [exact Hok|].
    eexists XA, YA, ZA, TA, _, XR, YR, ZR, TR, T0a, T1a, S0a, S1a, S2a, S3a, U0a, U1a, V0a, V1a, V2a, V3a,
      b1a, b2a, bBa, c1a, c2a, cBa.
    split; [exact Hdd|]. split; [|].
    2: { cbv [Cst CbN CbE PtN PtE DecW].
         seprewrite (split_bytes pbuf Rb (Ab ++ Mb) HRb).
         seprewrite (split_bytes (pbuf .+ 32) Ab Mb HAb).
         ecancel_assumption. }
    apply ge_cache_value.
  Qed.
End Proofs.

#[global] Existing Instances spec_of_vf_decode.

Print Assumptions vf_decode_ok.
Print Assumptions decode_combine.
