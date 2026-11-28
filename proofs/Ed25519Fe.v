(** Jalon 4 : fonctions du corps utilisées par le décodage des points ([ge_decode]), dérivées par Rupicola.
    - [fe_x2pre] : y² - 1 et d·y² + 1 (RFC 8032 §5.1.3, avant l'inversion) ;
    - [fe_sq], [fe_mul2], [fe_neg], [fe_copy1], [fe_const] : carré, produit, opposé, copie, constante. *)
Require Import coqutil.Word.Bitwidth.
Require Import Rupicola.Lib.Api. Import bedrock2.WeakestPrecondition.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Local Open Scope Z_scope.

Section Gallina.
  Local Open Scope Zmod_scope.
  Context {m : Z}.

  (** Numérateur y² - 1 et dénominateur d·y² + 1, en bornes serrées (produit par 1). *)
  Definition fe_x2pre_gallina (Dc Y N W : Zmod m) : \<< Zmod m, Zmod m \>> :=
    let/n U := stack (Y ^ 2) in
    let/n ONE := stack (Zmod.of_Z _ 1) in
    let/n N := U - ONE in
    let/n N := N * ONE in
    let/n V := stack (Dc * U) in
    let/n W := V + ONE in
    let/n W := W * ONE in
    \<N, W\>.

  Definition fe_sq_gallina (X U : Zmod m) : Zmod m := let/n U := X ^ 2 in U.
  Definition fe_mul2_gallina (X Y Z : Zmod m) : Zmod m := let/n Z := X * Y in Z.
  Definition fe_neg_gallina (X Z : Zmod m) : Zmod m :=
    let/n ZERO := stack (Zmod.of_Z _ 0) in
    let/n ONE := stack (Zmod.of_Z _ 1) in
    let/n Z := ZERO - X in
    let/n Z := Z * ONE in
    Z.
  Definition fe_copy1_gallina (X Z : Zmod m) : Zmod m := let/n Z := X in Z.
  Definition fe_const0_gallina (Z : Zmod m) : Zmod m := let/n Z := Zmod.of_Z _ 0 in Z.
  Definition fe_const1_gallina (Z : Zmod m) : Zmod m := let/n Z := Zmod.of_Z _ 1 in Z.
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
  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.

  Lemma unsigned_of_Z_1' : Zmod.unsigned (bits.of_Z width 1) = 1.
  Proof using BW. apply bits.unsigned_1. clear -BW. pose proof width_pos. lia. Qed.
  Lemma unsigned_of_Z_0' : Zmod.unsigned (bits.of_Z width 0) = 0.
  Proof using. apply Zmod.unsigned_0. Qed.
  Hint Resolve unsigned_of_Z_0' unsigned_of_Z_1' : compiler_side_conditions.

  Instance spec_of_fe_x2pre : spec_of "fe_x2pre" :=
    fnspec! "fe_x2pre" (pD pY pN pW : word) / (oN oW : option bounds) (Dc Y N W : Zmod M) R,
    { requires tr mem :=
        (FElem (Some tight_bounds) pD Dc * FElem (Some tight_bounds) pY Y * FElem oN pN N * FElem oW pW W * R)%sep mem;
      ensures tr' mem' :=
        tr = tr' /\ exists N' W' : Zmod M, fe_x2pre_gallina Dc Y N W = \<N', W'\> /\
          (FElem (Some tight_bounds) pD Dc * FElem (Some tight_bounds) pY Y
           * FElem (Some tight_bounds) pN N' * FElem (Some tight_bounds) pW W' * R)%sep mem' }.

  Instance spec_of_fe_sq : spec_of "fe_sq" :=
    fnspec! "fe_sq" (pX pU : word) / (oU : option bounds) (X U : Zmod M) R,
    { requires tr mem := (FElem (Some tight_bounds) pX X * FElem oU pU U * R)%sep mem;
      ensures tr' mem' := tr = tr' /\
        (FElem (Some tight_bounds) pX X * FElem (Some tight_bounds) pU (fe_sq_gallina X U) * R)%sep mem' }.

  Instance spec_of_fe_mul2 : spec_of "fe_mul2" :=
    fnspec! "fe_mul2" (pX pY pZ : word) / (oZ : option bounds) (X Y Z : Zmod M) R,
    { requires tr mem := (FElem (Some tight_bounds) pX X * FElem (Some tight_bounds) pY Y * FElem oZ pZ Z * R)%sep mem;
      ensures tr' mem' := tr = tr' /\
        (FElem (Some tight_bounds) pX X * FElem (Some tight_bounds) pY Y
         * FElem (Some tight_bounds) pZ (fe_mul2_gallina X Y Z) * R)%sep mem' }.

  Instance spec_of_fe_neg : spec_of "fe_neg" :=
    fnspec! "fe_neg" (pX pZ : word) / (oZ : option bounds) (X Z : Zmod M) R,
    { requires tr mem := (FElem (Some tight_bounds) pX X * FElem oZ pZ Z * R)%sep mem;
      ensures tr' mem' := tr = tr' /\
        (FElem (Some tight_bounds) pX X * FElem (Some tight_bounds) pZ (fe_neg_gallina X Z) * R)%sep mem' }.

  Instance spec_of_fe_copy1 : spec_of "fe_copy1" :=
    fnspec! "fe_copy1" (pX pZ : word) / (oZ : option bounds) (X Z : Zmod M) R,
    { requires tr mem := (FElem (Some tight_bounds) pX X * FElem oZ pZ Z * R)%sep mem;
      ensures tr' mem' := tr = tr' /\
        (FElem (Some tight_bounds) pX X * FElem (Some tight_bounds) pZ (fe_copy1_gallina X Z) * R)%sep mem' }.

  Instance spec_of_fe_const0 : spec_of "fe_const0" :=
    fnspec! "fe_const0" (pZ : word) / (oZ : option bounds) (Z : Zmod M) R,
    { requires tr mem := (FElem oZ pZ Z * R)%sep mem;
      ensures tr' mem' := tr = tr' /\ (FElem (Some tight_bounds) pZ (fe_const0_gallina Z) * R)%sep mem' }.

  Instance spec_of_fe_const1 : spec_of "fe_const1" :=
    fnspec! "fe_const1" (pZ : word) / (oZ : option bounds) (Z : Zmod M) R,
    { requires tr mem := (FElem oZ pZ Z * R)%sep mem;
      ensures tr' mem' := tr = tr' /\ (FElem (Some tight_bounds) pZ (fe_const1_gallina Z) * R)%sep mem' }.

  Derive fe_const0_body SuchThat
         (defn! "fe_const0" ("Z") { fe_const0_body }, implements (fe_const0_gallina (m:=M)) using [from_word])
         As fe_const0_correct.
  Proof. compile. Qed.

  Derive fe_const1_body SuchThat
         (defn! "fe_const1" ("Z") { fe_const1_body }, implements (fe_const1_gallina (m:=M)) using [from_word])
         As fe_const1_correct.
  Proof. compile. Qed.

  Derive fe_x2pre_body SuchThat
         (defn! "fe_x2pre" ("Dc", "Y", "N", "W") { fe_x2pre_body },
           implements (fe_x2pre_gallina (m:=M)) using [square; mul; add; sub; from_word])
         As fe_x2pre_correct.
  Proof. compile. Qed.

  Derive fe_sq_body SuchThat
         (defn! "fe_sq" ("X", "U") { fe_sq_body }, implements (fe_sq_gallina (m:=M)) using [square])
         As fe_sq_correct.
  Proof. compile. Qed.

  Derive fe_mul2_body SuchThat
         (defn! "fe_mul2" ("X", "Y", "Z") { fe_mul2_body }, implements (fe_mul2_gallina (m:=M)) using [mul])
         As fe_mul2_correct.
  Proof. compile. Qed.

  Derive fe_neg_body SuchThat
         (defn! "fe_neg" ("X", "Z") { fe_neg_body }, implements (fe_neg_gallina (m:=M)) using [mul; sub; from_word])
         As fe_neg_correct.
  Proof. compile. Qed.

  Derive fe_copy1_body SuchThat
         (defn! "fe_copy1" ("X", "Z") { fe_copy1_body }, implements (fe_copy1_gallina (m:=M)) using [felem_copy])
         As fe_copy1_correct.
  Proof. compile. Qed.
End __.

#[global] Existing Instances spec_of_fe_x2pre spec_of_fe_sq spec_of_fe_mul2 spec_of_fe_neg spec_of_fe_copy1 spec_of_fe_const0 spec_of_fe_const1.
