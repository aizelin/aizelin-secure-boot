(** Jalon 5.3 : prédicats de séparation groupés pour [ed25519_verify] ([src/verify/Verify5Code.v]) : un point, un point en cache,
    les constantes, la zone de travail de [ge_decode] et celle de [ge_peq]. Les adresses sont écrites comme dans les
    spécifications des fonctions appelées ([p .+ 40], [p .+ 80 .+ 40]) pour que [ecancel_assumption] les reconnaisse. *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519.
From AizelinSBProofs Require Import Ed25519ScCheck.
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
Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).

(** Point (X, Y, Z, T à +0, +40, +80, +120), éléments quelconques / serrés. *)
Definition PtN (p : bits 32) (X Y Z T : F) := (FN p X * FN (p .+ 40) Y * FN (p .+ 80) Z * FN (p .+ 120) T)%sep.
Definition PtE (p : bits 32) (X Y Z T : F) := (FE p X * FE (p .+ 40) Y * FE (p .+ 80) Z * FE (p .+ 120) T)%sep.
(** Point en cache : le point, puis K à +160. *)
Definition CbN (p : bits 32) (X Y Z T K : F) := (PtN p X Y Z T * FN (p .+ 160) K)%sep.
Definition CbE (p : bits 32) (X Y Z T K : F) := (PtE p X Y Z T * FE (p .+ 160) K)%sep.
(** Constantes : d, sqrt(-1), point de base en cache à +80. *)
Definition Cst (p : bits 32) (Dc SQ BX BY BZ BT BK : F) := (FE p Dc * FE (p .+ 40) SQ * CbE (p .+ 80) BX BY BZ BT BK)%sep.

(** Zone de travail de [ge_decode] (336 octets) : contenu quelconque. *)
Definition DecW (p : bits 32) : map.rep -> Prop := fun m => exists (T0 T1 S0 S1 S2 S3 : F) (b1 b2 bB : list byte),
  List.length b1 = 32%nat /\ List.length b2 = 32%nat /\ List.length bB = 32%nat /\
  (FN p T0 * FN (p .+ 40) T1 * FN (p .+ 80) S0 * FN (p .+ 80 .+ 40) S1 * FN (p .+ 80 .+ 80) S2 * FN (p .+ 80 .+ 120) S3
   * bytes (p .+ 80 .+ 160) b1 * bytes (p .+ 80 .+ 192) b2 * bytes (p .+ 304) bB)%sep m.

(** Zone de travail de [ge_peq] (144 octets) : contenu quelconque. *)
Definition PeqW (p : bits 32) : map.rep -> Prop := fun m => exists (W0 W1 : F) (b1 b2 : list byte),
  List.length b1 = 32%nat /\ List.length b2 = 32%nat /\
  (FN p W0 * FN (p .+ 40) W1 * bytes (p .+ 80) b1 * bytes (p .+ 112) b2)%sep m.

Lemma fe_drop_bounds (a : bits 32) (x : F) : Lift1Prop.impl1 (FE a x) (FN a x).
Proof. eapply drop_bounds_FElem. Qed.
Local Hint Resolve fe_drop_bounds : ecancel_impl.
Local Ltac ecancel_assumption ::= ecancel_assumption_impl.

Lemma PtE_PtN p X Y Z T : Lift1Prop.impl1 (PtE p X Y Z T) (PtN p X Y Z T).
Proof. unfold PtE, PtN. intros m H. ecancel_assumption. Qed.
Lemma CbE_CbN p X Y Z T K : Lift1Prop.impl1 (CbE p X Y Z T K) (CbN p X Y Z T K).
Proof. unfold CbE, CbN, PtE, PtN. intros m H. ecancel_assumption. Qed.

(** Huit mots de 32 bits (un scalaire de 32 octets) à [p]. *)
Definition S8 (p r0 r1 r2 r3 r4 r5 r6 r7 : bits 32) :=
  (scalar32 p r0 * scalar32 (p .+ 4) r1 * scalar32 (p .+ 8) r2 * scalar32 (p .+ 12) r3 * scalar32 (p .+ 16) r4
   * scalar32 (p .+ 20) r5 * scalar32 (p .+ 24) r6 * scalar32 (p .+ 28) r7)%sep.

Lemma S8_bytes p r0 r1 r2 r3 r4 r5 r6 r7 :
  Lift1Prop.iff1 (S8 p r0 r1 r2 r3 r4 r5 r6 r7) (array ptsto (bits.of_Z 32 1) p (lbs [r0; r1; r2; r3; r4; r5; r6; r7])).
Proof. exact (limbs_bytes p r0 r1 r2 r3 r4 r5 r6 r7). Qed.
