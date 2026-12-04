(** Jalon 6a (ii) (4b), pièce 3 : l'appel de haut niveau [MetricLeakageSemantics.call] de ["ed25519_verify"] sur [fs_total],
    pour tout [pick_sp], à partir de [VerifyPre] (la précondition de [spec_of_ed25519_verify], variables fantômes quantifiées
    existentiellement : seuls restent visibles le tampon [pbuf] = [Rb ++ Ab ++ Mb], [pS] = [Sb], les constantes [pC], la zone
    de travail [pW]) et résultat [rets = [ok]] avec [ok] = 1 si et seulement si [Ed25519.verify ... = true] (aucune hypothèse
    sur la mémoire finale).
    Chaîne : [ed25519_verify_closed] (spécification simple, [ext_spec := deleakaged_ext_spec ext0]) -> [metricleakage_to_plain_call]
    -> [MetricLeakageSemantics.weaken_call]. Aucun axiome, aucun [Admitted]. *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
Require Import bedrock2.SemanticsRelations.
From AizelinSB Require Import Ed25519.
From AizelinSB Require Sha512 Sha512Mem Sha512Sched.
From AizelinSBProofs Require Import Ed25519VerifyMem Ed25519PointZ Ed25519Verify Ed25519Closed Ed25519Table Boot0Isa Boot0Verify.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Existing Instance field_parameters.
Local Existing Instance frep25519.
Local Existing Instance frep25519_ok.
Local Existing Instance ext0_ok.

Local Notation F := (Zmod Specs.Field.M).
Local Notation u := Zmod.unsigned.
Local Notation parr := Sha512Mem.parr.
Local Notation bytes p bs := (array ptsto (bits.of_Z 32 1) p bs).
Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).

(** Précondition de [ed25519_verify] sans les variables fantômes (quantifiées existentiellement) ; [mH] est la mémoire du
    modèle de la machine ([Boot0Isa.mem32]). *)
Definition VerifyPre (mH : @map.rep (bits 32) byte Boot0Isa.mem32) (pbuf len pS pC pW : bits 32) (Rb Ab Mb Sb : list byte) : Prop :=
  exists (a0 a1 a2 a3 a4 a5 a6 a7 k0 k1 k2 k3 k4 k5 k6 k7 : bits 32)
    (Dc SQ BX BY BZ BT BK LX LY LZ LT RX RY RZ RT C0 C1 C2 C3 C4 AX AY AZ AT AK T0 T1 S0 S1 S2 S3 U0 U1 V0 V1 V2 V3 W0 W1 : F)
    (b1 b2 bB c1 c2 cB p1 p2 tb ob : list byte) (ws ss ks hs : list (bits 32 * bits 32))
    (R : @map.rep (bits 32) byte Boot0Isa.mem32 -> Prop),
    (bytes pbuf (Rb ++ Ab ++ Mb) * bytes pS Sb * Cst pC Dc SQ BX BY BZ BT BK * S8 pW a0 a1 a2 a3 a4 a5 a6 a7
      * S8 (pW .+ 32) k0 k1 k2 k3 k4 k5 k6 k7 * PtN (pW .+ 64) LX LY LZ LT * PtN (pW .+ 224) RX RY RZ RT
      * CbN (pW .+ 384) C0 C1 C2 C3 C4 * CbN (pW .+ 584) AX AY AZ AT AK
      * DecW (pW .+ 784) T0 T1 S0 S1 S2 S3 b1 b2 bB * PeqW (pW .+ 1120) W0 W1 p1 p2
      * parr (pW .+ 1264) ws * parr (pW .+ 1904) ss * parr (pW .+ 1968) ks * parr (pW .+ 2608) hs
      * bytes (pW .+ 2672) tb * bytes (pW .+ 2928) ob * DecW (pW .+ 2992) U0 U1 V0 V1 V2 V3 c1 c2 cB * R)%sep mH /\
    List.length Rb = 32%nat /\ List.length Ab = 32%nat /\ List.length Sb = 32%nat /\
    u len = Z.of_nat (List.length (Rb ++ Ab ++ Mb)) /\
    List.length b1 = 32%nat /\ List.length b2 = 32%nat /\ List.length bB = 32%nat /\
    List.length c1 = 32%nat /\ List.length c2 = 32%nat /\ List.length cB = 32%nat /\
    List.length p1 = 32%nat /\ List.length p2 = 32%nat /\ List.length ob = 64%nat /\
    List.length ws = 80%nat /\ List.length ss = 8%nat /\ List.length ks = 80%nat /\ List.length hs = 8%nat /\
    List.length tb = 256%nat /\
    Sha512Sched.vals ks = Sha512.K /\ u Dc = Ed25519.d /\ u SQ = Ed25519.sqrt_m1 /\
    Ed25519PointZ.uP BX BY BZ BT = Ed25519.B /\ BK = Zmod.mul (Zmod.add BT BT) Dc.

(** La postcondition retenue : trace inchangée, un seul résultat [ok] valant 0 ou 1, et [ok = 1] si et seulement si la
    signature est valide. *)
Definition VerifyPost (t : Semantics.trace) (Rb Ab Mb Sb : list byte) :
  LeakageSemantics.leakage -> Semantics.trace -> @map.rep (bits 32) byte Boot0Isa.mem32 -> list (bits 32) -> bedrock2.MetricLogging.MetricLog -> Prop :=
  fun _ t' _ rets _ =>
    t' = t /\ exists ok : bits 32, rets = [ok] /\ (u ok = 0 \/ u ok = 1) /\
      (u ok = 1 <-> Ed25519.verify (List.map Byte.byte.unsigned Ab) (List.map Byte.byte.unsigned Mb)
                      (List.map Byte.byte.unsigned Rb ++ List.map Byte.byte.unsigned Sb) = true).

Lemma verify_call (pick_sp : LeakageSemantics.PickSp) (pbuf len pS pC pW : bits 32) (Rb Ab Mb Sb : list byte)
  (mH : @map.rep (bits 32) byte Boot0Isa.mem32) (kH : LeakageSemantics.leakage) (t : Semantics.trace) (mcH : bedrock2.MetricLogging.MetricLog) :
  VerifyPre mH pbuf len pS pC pW Rb Ab Mb Sb ->
  @MetricLeakageSemantics.call 32 _ Boot0Isa.mem32 (SortedListString.map (bits 32)) ext0 pick_sp (map.of_list fs_total) "ed25519_verify" kH t mH
    [pbuf; len; pS; pC; pW] (Spilling.cost_spill_spec mcH) (VerifyPost t Rb Ab Mb Sb).
Proof.
  intros Hp. unfold VerifyPre in Hp.
  repeat lazymatch goal with H : ex _ |- _ => let x := fresh "x" in destruct H as [x H] end.
  eapply MetricLeakageSemantics.weaken_call.
  - eapply metricleakage_to_plain_call.
    eapply (@ed25519_verify_closed (@deleakaged_ext_spec 32 _ Boot0Isa.mem32 ext0) (@deleakaged_ext_spec_ok 32 _ Boot0Isa.mem32 ext0 ext0_ok) pick_sp).
    exact Hp.
  - intros k' t' m' rets mc' Hq. cbv beta in Hq.
    destruct Hq as (ok & Hrets & Htr & Hok & Hiff & _). subst rets.
    unfold VerifyPost. split; [exact Htr|]. exists ok. split; [reflexivity | split; [exact Hok | exact Hiff]].
Qed.

Print Assumptions verify_call.
