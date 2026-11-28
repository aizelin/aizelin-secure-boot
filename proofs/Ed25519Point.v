(** Jalon 4 : points d'Edwards en coordonnées étendues (X, Y, Z, T), code bedrock2 dérivé par Rupicola depuis des modèles
    Gallina sur [Zmod M] (comme [Crypto.Bedrock.Group.ScalarMult.LadderStep] de fiat-crypto), avec les opérations du corps
    de fiat. Les formules sont celles de [Ed25519.padd] (RFC 8032 §5.1.4), réordonnées : les valeurs calculées sont égales
    (et non seulement projectivement équivalentes) à celles de la spécification.
    - [ge_add] : R := R + Q, Q donné sous forme « en cache » (X, Y, Z, K) avec K = 2·d·T (8 arguments, limite du compilateur).
    - [ge_dbl] : R := R + R (même formule, [padd R R]).
    - [ge_cache] : K := 2·d·T. *)
Require Import coqutil.Word.Bitwidth.
Require Import Rupicola.Lib.Api. Import bedrock2.WeakestPrecondition.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Local Open Scope Z_scope.

Section Gallina.
  Local Open Scope Zmod_scope.
  Context {m : Z}.

  Definition ge_add_gallina (X1 Y1 Z1 T1 X2 Y2 Z2 K2 : Zmod m) : \<< Zmod m, Zmod m, Zmod m, Zmod m \>> :=
    let/n A := stack (Y1 - X1) in
    let/n U := stack (Y2 - X2) in
    let/n A := A * U in
    let/n B := stack (Y1 + X1) in
    let/n U := Y2 + X2 in
    let/n B := B * U in
    let/n C := stack (T1 * K2) in
    let/n D := stack (Z1 + Z1) in
    let/n D := D * Z2 in
    let/n E := stack (B - A) in
    let/n F := stack (D - C) in
    let/n G := stack (D + C) in
    let/n H := stack (B + A) in
    let/n X1 := E * F in
    let/n Y1 := G * H in
    let/n Z1 := F * G in
    let/n T1 := E * H in
    \<X1, Y1, Z1, T1\>.

  Definition ge_dbl_gallina (Dc X1 Y1 Z1 T1 : Zmod m) : \<< Zmod m, Zmod m, Zmod m, Zmod m \>> :=
    let/n A := stack (Y1 - X1) in
    let/n A := A ^ 2 in
    let/n B := stack (Y1 + X1) in
    let/n B := B ^ 2 in
    let/n C := stack (T1 + T1) in
    let/n C := C * T1 in
    let/n C := C * Dc in
    let/n D := stack (Z1 + Z1) in
    let/n D := D * Z1 in
    let/n E := stack (B - A) in
    let/n F := stack (D - C) in
    let/n G := stack (D + C) in
    let/n H := stack (B + A) in
    let/n X1 := E * F in
    let/n Y1 := G * H in
    let/n Z1 := F * G in
    let/n T1 := E * H in
    \<X1, Y1, Z1, T1\>.

  Definition ge_cache_gallina (Dc T K : Zmod m) : Zmod m :=
    let/n K := T + T in
    let/n K := K * Dc in
    K.

  Definition ge_copy_gallina (RX RY RZ RT PX PY PZ PT : Zmod m) : \<< Zmod m, Zmod m, Zmod m, Zmod m \>> :=
    let/n RX := PX in
    let/n RY := PY in
    let/n RZ := PZ in
    let/n RT := PT in
    \<RX, RY, RZ, RT\>.

  (** Neutre (0, 1, 1, 0) de [Ed25519.neutral]. *)
  Definition ge_zero_gallina (RX RY RZ RT : Zmod m) : \<< Zmod m, Zmod m, Zmod m, Zmod m \>> :=
    let/n RX := Zmod.of_Z _ 0 in
    let/n RY := Zmod.of_Z _ 1 in
    let/n RZ := Zmod.of_Z _ 1 in
    let/n RT := Zmod.of_Z _ 0 in
    \<RX, RY, RZ, RT\>.
End Gallina.

Section __.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {mem: map.map word Byte.byte}.
  Context {locals: map.map String.string word}.
  Context {ext_spec: bedrock2.Semantics.ExtSpec}.
  Context {mem_ok : map.ok mem}.
  Context {locals_ok : map.ok locals}.
  Context {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Context {field_parameters : FieldParameters}
          {field_representaton : FieldRepresentation}
          {field_representation_ok : FieldRepresentation_ok}.
  Hint Resolve relax_bounds : compiler.
  Existing Instance felem_alloc.

  Instance spec_of_ge_add : spec_of "ge_add" :=
    fnspec! "ge_add" (pX1 pY1 pZ1 pT1 pX2 pY2 pZ2 pK2 : word) / (X1 Y1 Z1 T1 X2 Y2 Z2 K2 : Zmod M) R,
    { requires tr mem :=
        (FElem (Some tight_bounds) pX1 X1 * FElem (Some tight_bounds) pY1 Y1
         * FElem (Some tight_bounds) pZ1 Z1 * FElem (Some tight_bounds) pT1 T1
         * FElem (Some tight_bounds) pX2 X2 * FElem (Some tight_bounds) pY2 Y2
         * FElem (Some tight_bounds) pZ2 Z2 * FElem (Some tight_bounds) pK2 K2 * R)%sep mem;
      ensures tr' mem' :=
        tr = tr' /\ exists X3 Y3 Z3 T3 : Zmod M,
          ge_add_gallina X1 Y1 Z1 T1 X2 Y2 Z2 K2 = \<X3, Y3, Z3, T3\> /\
          (FElem (Some tight_bounds) pX1 X3 * FElem (Some tight_bounds) pY1 Y3
           * FElem (Some tight_bounds) pZ1 Z3 * FElem (Some tight_bounds) pT1 T3
           * FElem (Some tight_bounds) pX2 X2 * FElem (Some tight_bounds) pY2 Y2
           * FElem (Some tight_bounds) pZ2 Z2 * FElem (Some tight_bounds) pK2 K2 * R)%sep mem' }.

  Instance spec_of_ge_dbl : spec_of "ge_dbl" :=
    fnspec! "ge_dbl" (pD pX1 pY1 pZ1 pT1 : word) / (Dc X1 Y1 Z1 T1 : Zmod M) R,
    { requires tr mem :=
        (FElem (Some tight_bounds) pD Dc
         * FElem (Some tight_bounds) pX1 X1 * FElem (Some tight_bounds) pY1 Y1
         * FElem (Some tight_bounds) pZ1 Z1 * FElem (Some tight_bounds) pT1 T1 * R)%sep mem;
      ensures tr' mem' :=
        tr = tr' /\ exists X3 Y3 Z3 T3 : Zmod M,
          ge_dbl_gallina Dc X1 Y1 Z1 T1 = \<X3, Y3, Z3, T3\> /\
          (FElem (Some tight_bounds) pD Dc
           * FElem (Some tight_bounds) pX1 X3 * FElem (Some tight_bounds) pY1 Y3
           * FElem (Some tight_bounds) pZ1 Z3 * FElem (Some tight_bounds) pT1 T3 * R)%sep mem' }.

  Instance spec_of_ge_cache : spec_of "ge_cache" :=
    fnspec! "ge_cache" (pD pT pK : word) / (Dc T K : Zmod M) R,
    { requires tr mem :=
        (FElem (Some tight_bounds) pD Dc * FElem (Some tight_bounds) pT T * FElem (Some tight_bounds) pK K * R)%sep mem;
      ensures tr' mem' :=
        tr = tr' /\
          (FElem (Some tight_bounds) pD Dc * FElem (Some tight_bounds) pT T
           * FElem (Some tight_bounds) pK (ge_cache_gallina Dc T K) * R)%sep mem' }.

  Instance spec_of_ge_copy : spec_of "ge_copy" :=
    fnspec! "ge_copy" (pRX pRY pRZ pRT pPX pPY pPZ pPT : word) / (RX RY RZ RT PX PY PZ PT : Zmod M) R,
    { requires tr mem :=
        (FElem (Some tight_bounds) pRX RX * FElem (Some tight_bounds) pRY RY
         * FElem (Some tight_bounds) pRZ RZ * FElem (Some tight_bounds) pRT RT
         * FElem (Some tight_bounds) pPX PX * FElem (Some tight_bounds) pPY PY
         * FElem (Some tight_bounds) pPZ PZ * FElem (Some tight_bounds) pPT PT * R)%sep mem;
      ensures tr' mem' :=
        tr = tr' /\ exists X3 Y3 Z3 T3 : Zmod M,
          ge_copy_gallina RX RY RZ RT PX PY PZ PT = \<X3, Y3, Z3, T3\> /\
          (FElem (Some tight_bounds) pRX X3 * FElem (Some tight_bounds) pRY Y3
           * FElem (Some tight_bounds) pRZ Z3 * FElem (Some tight_bounds) pRT T3
           * FElem (Some tight_bounds) pPX PX * FElem (Some tight_bounds) pPY PY
           * FElem (Some tight_bounds) pPZ PZ * FElem (Some tight_bounds) pPT PT * R)%sep mem' }.

  Instance spec_of_ge_zero : spec_of "ge_zero" :=
    fnspec! "ge_zero" (pRX pRY pRZ pRT : word) / (RX RY RZ RT : Zmod M) R,
    { requires tr mem :=
        (FElem None pRX RX * FElem None pRY RY * FElem None pRZ RZ * FElem None pRT RT * R)%sep mem;
      ensures tr' mem' :=
        tr = tr' /\ exists X3 Y3 Z3 T3 : Zmod M,
          ge_zero_gallina RX RY RZ RT = \<X3, Y3, Z3, T3\> /\
          (FElem (Some tight_bounds) pRX X3 * FElem (Some tight_bounds) pRY Y3
           * FElem (Some tight_bounds) pRZ Z3 * FElem (Some tight_bounds) pRT T3 * R)%sep mem' }.

  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.

  Lemma unsigned_of_Z_1 : Zmod.unsigned (bits.of_Z width 1) = 1.
  Proof using BW. apply bits.unsigned_1. clear -BW. pose proof width_pos. lia. Qed.
  Lemma unsigned_of_Z_0 : Zmod.unsigned (bits.of_Z width 0) = 0.
  Proof using. apply Zmod.unsigned_0. Qed.
  Hint Resolve unsigned_of_Z_0 unsigned_of_Z_1 : compiler_side_conditions.

  Derive ge_add_body SuchThat
         (defn! "ge_add" ("X1", "Y1", "Z1", "T1", "X2", "Y2", "Z2", "K2") { ge_add_body },
           implements (ge_add_gallina (m:=M)) using [mul; add; sub])
         As ge_add_correct.
  Proof. compile. Qed.

  Derive ge_dbl_body SuchThat
         (defn! "ge_dbl" ("Dc", "X1", "Y1", "Z1", "T1") { ge_dbl_body },
           implements (ge_dbl_gallina (m:=M)) using [mul; add; sub; square])
         As ge_dbl_correct.
  Proof. compile. Qed.

  Derive ge_cache_body SuchThat
         (defn! "ge_cache" ("Dc", "T", "K") { ge_cache_body },
           implements (ge_cache_gallina (m:=M)) using [mul; add])
         As ge_cache_correct.
  Proof. compile. Qed.
  Derive ge_copy_body SuchThat
         (defn! "ge_copy" ("RX", "RY", "RZ", "RT", "PX", "PY", "PZ", "PT") { ge_copy_body },
           implements (ge_copy_gallina (m:=M)) using [felem_copy])
         As ge_copy_correct.
  Proof. compile. Qed.

  Derive ge_zero_body SuchThat
         (defn! "ge_zero" ("RX", "RY", "RZ", "RT") { ge_zero_body },
           implements (ge_zero_gallina (m:=M)) using [from_word])
         As ge_zero_correct.
  Proof. compile. Qed.
End __.

#[global] Existing Instances spec_of_ge_add spec_of_ge_dbl spec_of_ge_cache spec_of_ge_copy spec_of_ge_zero.
