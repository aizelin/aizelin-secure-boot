(** Lecture et écriture grand-boutiste de mots de 32 bits ; chargement d'un mot de 64 bits d'un bloc. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String.
Import ListNotations.
From AizelinSB Require Import Sha512 Sha512Bits Sha512Code Sha512Mem Sha512Prims.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Global Instance spec_of_be32 : spec_of "be32" :=
    fnspec! "be32" p / (b0 b1 b2 b3 : Init.Byte.byte) R ~> v,
    { requires k t m := m =* array ptsto (bits.of_Z 32 1) p [b0; b1; b2; b3] * R;
      ensures K T M := T = t /\ M = m /\ (exists k', K = k' ++ k) /\
        Zmod.unsigned v = be_word [byte.unsigned b0; byte.unsigned b1; byte.unsigned b2; byte.unsigned b3] }.

  Lemma be32_ok : program_logic_goal_for_function! be32.
  Proof.
    repeat straightline.
    seprewrite_in (array_cons (mem := mem) ptsto (bits.of_Z 32 1)) H.
    seprewrite_in (array_cons (mem := mem) ptsto (bits.of_Z 32 1)) H.
    seprewrite_in (array_cons (mem := mem) ptsto (bits.of_Z 32 1)) H.
    seprewrite_in (array_cons (mem := mem) ptsto (bits.of_Z 32 1)) H.
    seprewrite_in (array_nil (mem := mem) ptsto (bits.of_Z 32 1)) H.
    assert (E2: (p + bits.of_Z 32 1 + bits.of_Z 32 1)%Zmod = (p + bits.of_Z 32 2)%Zmod) by ring.
    assert (E3: (p + bits.of_Z 32 2 + bits.of_Z 32 1)%Zmod = (p + bits.of_Z 32 3)%Zmod) by ring.
    rewrite E2 in H. rewrite E3 in H.
    repeat straightline.
    split; [close_trace|].
    pose proof (byte.unsigned_range b0) as R0. pose proof (byte.unsigned_range b1) as R1.
    pose proof (byte.unsigned_range b2) as R2. pose proof (byte.unsigned_range b3) as R3.
    subst v.
    change (Zmod.unsigned 24 mod 2 ^ Z.log2 32) with 24.
    change (Zmod.unsigned 16 mod 2 ^ Z.log2 32) with 16.
    change (Zmod.unsigned 8 mod 2 ^ Z.log2 32) with 8.
    rewrite be32_word by lia.
    cbn [be_word Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ]. ring.
  Qed.
End WithParameters.
