#!/usr/bin/env python3
"""Derive proofs/Field1305Gen.v de X25519/Field25519.v de fiat-crypto (meme revision) : corps 2^130-5 (Poly1305), paramétré par ext_spec
comme Field25519 (et non figé sur BasicC32Semantics comme Poly1305/Field1305.v), pour pouvoir composer avec le reste de la pile.
Usage : gen_field1305.py Field25519.v Field1305Gen.v"""
import sys, re
src = open(sys.argv[1]).read()
def rep(old, new, count=1):
    global src
    if src.count(old) != count: sys.exit("motif absent ou multiple: %r (%d)" % (old, src.count(old)))
    src = src.replace(old, new)
rep("Require Import Crypto.Spec.Curve25519.\n", "From Stdlib Require Import Zmod.\n")
rep("Definition n : nat := 10.", "Definition n : nat := 5.")
rep("Definition s : Z := 2^255.", "Definition s : Z := 2^130.")
rep("Definition c : list (Z * Z) := [(1, 19)]%Z.", "Definition c : list (Z * Z) := [(1, 5)]%Z.")
rep("""  Instance field_parameters : FieldParameters :=
    field_parameters_prefixed Curve25519.p Curve25519.M.a24 "fe25519_"%string.""",
"""  Instance field_parameters : FieldParameters.
  Proof using Type.
    let M := (eval vm_compute in (UnsaturatedSolinas.m s c)) in
    let a := constr:(Zmod.of_Z M 2) in
    eapply (field_parameters_prefixed M ((a - Zmod.of_Z _ 2) / Zmod.of_Z _ 4)%Zmod "fe1305_"%string).
  Defined.""")
rep("change felem_size_in_bytes with 40%Z.", "change felem_size_in_bytes with 20%Z.")
# retirer scmula24 (dépend de a24)
i = src.index("  Derive fe25519_scmula24")
j = src.index("End Field.")
src = src[:i] + src[j:]
src = src.replace("25519", "1305")
open(sys.argv[2], "w").write(src)
