(** Jalon 4 : x^((p+3)/8) = x^(2^252-2) (racine carrée du décodage, RFC 8032 §5.1.3), dérivé par la machinerie de
    [Crypto.Bedrock.Group.AdditionChains] de fiat-crypto (carrés et produits, boucles [downto]) ; la mise en place des
    indications ci-dessous reprend celle de ce fichier. *)
From Stdlib Require Import Zmod.
Require Import Rupicola.Lib.Api.
Require Import Rupicola.Lib.Loops.
Require Import Rupicola.Lib.ControlFlow.DownTo.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.Group.AdditionChains.
Local Open Scope Z_scope.

Section FElems.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {mem: map.map word Byte.byte}.
  Context {locals: map.map String.string word}.
  Context {ext_spec: bedrock2.Semantics.ExtSpec}.
  Context {mem_ok : map.ok mem}.
  Context {locals_ok : map.ok locals}.
  Context {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Context {field_parameters : FieldParameters}.
  Context {field_representaton : FieldRepresentation}.
  Context {field_representation_ok : FieldRepresentation_ok}.

  Hint Resolve relax_bounds : compiler.
  Create HintDb lowering.
  Hint Unfold exp_by_squaring : lowering.
  Hint Unfold exp_by_squaring_encoded : lowering.
  Hint Unfold exp_from_encoding : lowering.
  Hint Unfold exp_by_squaring_encoded_simple : lowering.
  Hint Unfold exp_from_encoding_simple : lowering.
  Hint Unfold run_length_encoding : lowering.
  Hint Unfold exp_square : lowering.
  Hint Unfold exp_square_and_multiply : lowering.

  Ltac lower_step :=
    match goal with
    | [ |- forall _, _ ] => intros
    | [ |- let _ := _ in _ = _ ] => intros
    | [ |- _ = let/n _ as _ := ?x in _] => is_var x; change (nlet _ ?x ?k) with (k x) at 1; cbv beta
    | [ |- _ = let/n _ as _ := (let/n _ as _ := _ in _) in _] => eapply letn_nested
    | [ |- _ = let/n _ as _ := _ in _] => eapply letn_equal with (body_l := fun _ => _)
    | [ |- _ = (_, let/n _ as _ := _ in _)] => eapply letn_paren_equal
    end.
  Ltac lower_setup :=
    autounfold with lowering;
    lazymatch goal with [ H := _ |- _ ] => subst H end;
    repeat simpl Nat.add;
    cbn -[Nat.iter ZmodDef.Zmod.pow].
  Ltac lower := lower_setup; repeat lower_step; reflexivity.

  Ltac compile_try_copy_pointer :=
    lazymatch goal with
    | [ |- WeakestPrecondition.cmd _ _ _ ?mem _ (_ (nlet_eq [ _ ] ?x _)) ] =>
      lazymatch goal with
      | [ H : ?pred mem |- _ ] =>
        lazymatch pred with
        | context [ ?data ?ptr x ] => simple eapply @compile_copy_pointer with (x_ptr := ptr) (Data := data)
        end
      end
    end.

  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.

  Ltac rewrite_exponentiation lemma :=
    lazymatch goal with
    | |- WeakestPrecondition.cmd _ _ _ ?mem _ (_ (?x ^ Z.pos ?n)%Zmod) =>
      eassert (?[rewritten] = (x ^ Z.pos n)%Zmod) as <- by (rewrite <- lemma by assumption; lower; reflexivity)
    end.

  Instance spec_of_pow22523 : spec_of "fe25519_pow22523" :=
    fnspec! "fe25519_pow22523" (sq_ptr x_ptr : word) / (sq x : Zmod M) R,
    { requires tr mem :=
        (FElem (Some tight_bounds) x_ptr x * FElem None sq_ptr sq * R)%sep mem;
      ensures tr' mem' :=
        tr = tr' /\ (FElem (Some tight_bounds) x_ptr x * FElem (Some tight_bounds) sq_ptr (exp (2^252-2) x) * R)%sep mem' }.

  Import LoopCompiler.
  Hint Resolve clean_width : compiler_side_conditions.
  Hint Extern 10 => lia : compiler_side_conditions.
  Hint Extern 1 => simple apply compile_square; shelve : compiler.
  Hint Extern 1 => simple apply compile_mul; shelve : compiler.
  Hint Extern 1 => compile_downto; shelve : compiler.
  Hint Extern 1 => compile_try_copy_pointer; shelve : compiler.
  Hint Extern 1 => rewrite_exponentiation exp_by_squaring_encoded_correct; shelve : compiler_cleanup.

  Derive fe25519_pow22523 SuchThat
         (defn! "fe25519_pow22523" ("res", "x") { fe25519_pow22523 },
          implements (exp (2^252-2)) using [square; mul])
         As fe25519_pow22523_correct.
  Proof. compile. Qed.
End FElems.

#[global] Existing Instance spec_of_pow22523.
