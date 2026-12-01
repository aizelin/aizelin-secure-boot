(** Jalon 5.4 : la table de fonctions bedrock2 de [ed25519_verify], en une seule liste [fs_total] (SHA-512, corps de fiat-crypto,
    fonctions dérivées par Rupicola, jalon 4, jalon 5), et la table concrète [FT] (au sens de [Semantics.env]) qui en découle.
    Cette liste est celle que [Ed25519Closed.v] ferme (spécification sans hypothèse d'appelé) et que [Ed25519J5Size.v] compile.
    Jalon 6a (b1) : [fe25519_carry_add] et [fe25519_carry_sub] (code mort : aucun appelant dans la table, `tools/ed25519/callgraph.pl`)
    n'y figurent plus ; [Ed25519J4Size.v] garde sa propre table, le jalon 4 reste reproductible. *)
From Stdlib Require Import ZArith List String.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
Require Crypto.Bedrock.Group.AdditionChains.
Require Import coqutil.Macros.WithBaseName.
From AizelinSB Require Import Sha512Code Ed25519Code Sc25519Code Verify5Code.
From AizelinSBProofs Require Ed25519Point Ed25519Fe Ed25519Pow.
Import ListNotations.
Local Open Scope string_scope.
Local Existing Instance Field25519.field_parameters.
Local Existing Instance Field25519.frep25519.
Local Existing Instance Field25519.frep25519_ok.

Definition fe25519_inv := AdditionChains.fe25519_inv (field_parameters:=Field25519.field_parameters).

Definition fs_sha512 : list (string * Syntax.func) :=
  &[,add64; bsig0; bsig1; ssig0; ssig1; be32; put_be32; blk_step; sched_step; round_step; copy_step; fold_step; compress;
     pad_step; copy_out; sha512].

Definition fs_field : list (string * Syntax.func) :=
  &[,fe25519_mul; fe25519_square; fe25519_add; fe25519_sub;
     fe25519_from_bytes; fe25519_to_bytes; fe25519_copy; fe25519_from_word; fe25519_inv].

Definition fs_derived : list (string * Syntax.func) :=
  [ ("ge_add", Ed25519Point.ge_add_body); ("ge_dbl", Ed25519Point.ge_dbl_body); ("ge_cache", Ed25519Point.ge_cache_body);
    ("ge_copy", Ed25519Point.ge_copy_body); ("ge_zero", Ed25519Point.ge_zero_body);
    ("fe_x2pre", Ed25519Fe.fe_x2pre_body); ("fe_sq", Ed25519Fe.fe_sq_body); ("fe_mul2", Ed25519Fe.fe_mul2_body);
    ("fe_neg", Ed25519Fe.fe_neg_body); ("fe_copy1", Ed25519Fe.fe_copy1_body); ("fe_const0", Ed25519Fe.fe_const0_body);
    ("fe_const1", Ed25519Fe.fe_const1_body); ("fe25519_pow22523", Ed25519Pow.fe25519_pow22523) ].

Definition fs_j4 : list (string * Syntax.func) :=
  &[,ge_smul_step; ge_smul; ge_decode_y; ge_recover_x; ge_decode; sc_sub_limb; sc_step; sc_reduce; bytes_eq].

Definition fs_j5 : list (string * Syntax.func) :=
  &[,sc_check; ge_dbl3; ge_peq; vf_decode; vf_hash; vf_right; vf_left; ed25519_verify].

Definition fs_total : list (string * Syntax.func) := fs_sha512 ++ fs_field ++ fs_derived ++ fs_j4 ++ fs_j5.

(** La table concrète, vue comme environnement bedrock2. *)
Definition FT : @map.rep String.string Syntax.func Semantics.env := @map.of_list String.string Syntax.func Semantics.env fs_total.
