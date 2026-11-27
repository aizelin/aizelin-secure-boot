(** Jalon 3 : pont entre l'arithmétique du corps GF(2^255-19) en bedrock2 (sortie de fiat-crypto, 32 bits)
    et les opérations du corps de [spec/Ed25519.v] ([fadd], [fsub], [fmul], [finv]).
    Le code bedrock2 et ses preuves viennent de fiat-crypto ([Crypto.Bedrock.End2End.X25519.Field25519],
    [Crypto.Bedrock.Group.AdditionChains]) ; ce fichier n'ajoute que les énoncés en termes de [Z] de la spécification. *)
From Stdlib Require Import ZArith List String.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.Map.SeparationLogic bedrock2.Array.
Require Import Rupicola.Lib.Api bedrock2.WeakestPreconditionProperties.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep25519.
Local Existing Instance frep25519_ok.

(** Le module de fiat est celui de la spécification. *)
Lemma M_is_p : Specs.Field.M = Ed25519.p.
Proof. vm_compute. reflexivity. Qed.


Lemma fz_add (a b : Zmod Specs.Field.M) : Zmod.unsigned (a + b)%Zmod = fadd (Zmod.unsigned a) (Zmod.unsigned b).
Proof. unfold fadd. rewrite Zmod.unsigned_add. f_equal; exact M_is_p. Qed.
Lemma fz_sub (a b : Zmod Specs.Field.M) : Zmod.unsigned (a - b)%Zmod = fsub (Zmod.unsigned a) (Zmod.unsigned b).
Proof. unfold fsub. rewrite Zmod.unsigned_sub. f_equal; exact M_is_p. Qed.
Lemma fz_mul (a b : Zmod Specs.Field.M) : Zmod.unsigned (a * b)%Zmod = fmul (Zmod.unsigned a) (Zmod.unsigned b).
Proof. unfold fmul. rewrite Zmod.unsigned_mul. f_equal; exact M_is_p. Qed.

Lemma size_40 : Z.to_nat felem_size_in_bytes = 40%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma OB_add : bin_outbounds (name:=Specs.Field.add) = loose_bounds. Proof. reflexivity. Qed.
Lemma OB_sub : bin_outbounds (name:=Specs.Field.sub) = loose_bounds. Proof. reflexivity. Qed.

Lemma square_model (a : Zmod Specs.Field.M) : Zmod.unsigned (un_model (name:=Specs.Field.square) a) = fmul (Zmod.unsigned a) (Zmod.unsigned a).
Proof.
  cbn [un_model un_square]. rewrite Zmod.unsigned_pow_nonneg_r by lia.
  unfold fmul. rewrite Z.pow_2_r. f_equal; try exact M_is_p.
Qed.

(** Spécifications d'appel de fiat, relues en termes de [Z]. *)
#[local] Coercion Z.to_nat : Z >-> nat.
Section Calls.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.

  Lemma call_binop_Z name (op : BinOp name) (f : Z -> Z -> Z)
    (Hf : forall a b, Zmod.unsigned (bin_model a b) = f (Zmod.unsigned a) (Zmod.unsigned b))
    (functions : Interface.map.rep) :
    spec_of_BinOp op functions ->
    forall (pout px py : bits 32) (x y : felem) (out : list byte) Rr tr mem,
      bounded_by bin_xbounds x -> bounded_by bin_ybounds y -> length out = felem_size_in_bytes ->
      (exists Rx, (FElem px x * Rx)%sep mem) -> (exists Ry, (FElem py y * Ry)%sep mem) ->
      (out$@pout * Rr)%sep mem ->
      WeakestPrecondition.call functions name tr mem [pout; px; py]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists out' : felem, Zmod.unsigned (feval out') = f (Zmod.unsigned (feval x)) (Zmod.unsigned (feval y))
            /\ bounded_by bin_outbounds out' /\ (FElem pout out' * Rr)%sep mem').
  Proof.
    intros Hs pout px py x y out Rr tr mem Hx Hy Hl HRx HRy Hout.
    unfold spec_of_BinOp, binop_spec in Hs.
    eapply WeakestPreconditionProperties.Proper_call; [ | eapply (Hs pout px py x y out Rr tr mem); refine (conj Hx (conj Hy (conj Hl (conj HRx (conj HRy Hout))))) ].
    intros tr' mem' rets (-> & -> & out' & Hev & Hb & Hm).
    split; [reflexivity|]. split; [reflexivity|]. exists out'. split; [ | exact (conj Hb Hm) ]. rewrite Hev. apply Hf.
  Qed.

  Lemma call_unop_Z name (op : UnOp name) (f : Z -> Z)
    (Hf : forall a, Zmod.unsigned (un_model a) = f (Zmod.unsigned a))
    (functions : Interface.map.rep) :
    spec_of_UnOp op functions ->
    forall (pout px : bits 32) (x : felem) (out : list byte) Rr tr mem,
      bounded_by un_xbounds x -> length out = felem_size_in_bytes ->
      (exists Rx, (FElem px x * Rx)%sep mem) ->
      (out$@pout * Rr)%sep mem ->
      WeakestPrecondition.call functions name tr mem [pout; px]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists out' : felem, Zmod.unsigned (feval out') = f (Zmod.unsigned (feval x))
            /\ bounded_by un_outbounds out' /\ (FElem pout out' * Rr)%sep mem').
  Proof.
    intros Hs pout px x out Rr tr mem Hx Hl HRx Hout.
    unfold spec_of_UnOp, unop_spec in Hs.
    eapply WeakestPreconditionProperties.Proper_call; [ | eapply (Hs pout px x out Rr tr mem); refine (conj Hx (conj Hl (conj HRx Hout))) ].
    intros tr' mem' rets (-> & -> & out' & Hev & Hb & Hm).
    split; [reflexivity|]. split; [reflexivity|]. exists out'. split; [ | exact (conj Hb Hm) ]. rewrite Hev. apply Hf.
  Qed.

  (** Addition, soustraction, multiplication, carré : les fonctions de fiat réalisent exactement [fadd], [fsub], [fmul]. *)

  Theorem fe25519_mul_Z (functions : Interface.map.rep) :
    Interface.map.get functions "fe25519_mul" = Some fe25519_mul ->
    forall (pout px py : bits 32) (x y : felem) (out : list byte) Rr tr mem,
      bounded_by loose_bounds x -> bounded_by loose_bounds y -> length out = 40%nat ->
      (exists Rx, (FElem px x * Rx)%sep mem) -> (exists Ry, (FElem py y * Ry)%sep mem) ->
      (out$@pout * Rr)%sep mem ->
      WeakestPrecondition.call functions "fe25519_mul" tr mem [pout; px; py]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists out' : felem, Zmod.unsigned (feval out') = fmul (Zmod.unsigned (feval x)) (Zmod.unsigned (feval y))
            /\ bounded_by tight_bounds out' /\ (FElem pout out' * Rr)%sep mem').
  Proof.
    intros H pout px py x y out Rr tr mem Hx Hy Hl HRx HRy Hout.
    pose proof (call_binop_Z _ bin_mul fmul) as C1. specialize (C1 fz_mul). specialize (C1 functions).
    pose proof (fe25519_mul_correct (ext_spec:=ext_spec) functions H) as C2.
    specialize (C1 C2 pout px py x y out Rr tr mem Hx Hy).
    specialize (C1 (eq_trans Hl (eq_sym size_40)) HRx HRy Hout). exact C1.
  Qed.

  Theorem fe25519_add_Z (functions : Interface.map.rep) :
    Interface.map.get functions "fe25519_add" = Some fe25519_add ->
    forall (pout px py : bits 32) (x y : felem) (out : list byte) Rr tr mem,
      bounded_by tight_bounds x -> bounded_by tight_bounds y -> length out = 40%nat ->
      (exists Rx, (FElem px x * Rx)%sep mem) -> (exists Ry, (FElem py y * Ry)%sep mem) ->
      (out$@pout * Rr)%sep mem ->
      WeakestPrecondition.call functions "fe25519_add" tr mem [pout; px; py]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists out' : felem, Zmod.unsigned (feval out') = fadd (Zmod.unsigned (feval x)) (Zmod.unsigned (feval y))
            /\ bounded_by loose_bounds out' /\ (FElem pout out' * Rr)%sep mem').
  Proof.
    intros H pout px py x y out Rr tr mem Hx Hy Hl HRx HRy Hout.
    pose proof (call_binop_Z _ bin_add fadd) as C1. specialize (C1 fz_add). specialize (C1 functions).
    pose proof (fe25519_add_correct (ext_spec:=ext_spec) functions H) as C2.
    specialize (C1 C2 pout px py x y out Rr tr mem Hx Hy).
    specialize (C1 (eq_trans Hl (eq_sym size_40)) HRx HRy Hout).
    eapply WeakestPreconditionProperties.Proper_call; [ | exact C1 ].
    intros tr' mem' rets (E1 & E2 & out' & Hev & Hb & Hm).
    refine (conj E1 (conj E2 (ex_intro _ out' (conj Hev (conj _ Hm))))).
    rewrite <- (OB_add); exact Hb.
  Qed.

  Theorem fe25519_sub_Z (functions : Interface.map.rep) :
    Interface.map.get functions "fe25519_sub" = Some fe25519_sub ->
    forall (pout px py : bits 32) (x y : felem) (out : list byte) Rr tr mem,
      bounded_by tight_bounds x -> bounded_by tight_bounds y -> length out = 40%nat ->
      (exists Rx, (FElem px x * Rx)%sep mem) -> (exists Ry, (FElem py y * Ry)%sep mem) ->
      (out$@pout * Rr)%sep mem ->
      WeakestPrecondition.call functions "fe25519_sub" tr mem [pout; px; py]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists out' : felem, Zmod.unsigned (feval out') = fsub (Zmod.unsigned (feval x)) (Zmod.unsigned (feval y))
            /\ bounded_by loose_bounds out' /\ (FElem pout out' * Rr)%sep mem').
  Proof.
    intros H pout px py x y out Rr tr mem Hx Hy Hl HRx HRy Hout.
    pose proof (call_binop_Z _ bin_sub fsub) as C1. specialize (C1 fz_sub). specialize (C1 functions).
    pose proof (fe25519_sub_correct (ext_spec:=ext_spec) functions H) as C2.
    specialize (C1 C2 pout px py x y out Rr tr mem Hx Hy).
    specialize (C1 (eq_trans Hl (eq_sym size_40)) HRx HRy Hout).
    eapply WeakestPreconditionProperties.Proper_call; [ | exact C1 ].
    intros tr' mem' rets (E1 & E2 & out' & Hev & Hb & Hm).
    refine (conj E1 (conj E2 (ex_intro _ out' (conj Hev (conj _ Hm))))).
    rewrite <- (OB_sub); exact Hb.
  Qed.

  Theorem fe25519_carry_add_Z (functions : Interface.map.rep) :
    Interface.map.get functions "fe25519_carry_add" = Some fe25519_carry_add ->
    forall (pout px py : bits 32) (x y : felem) (out : list byte) Rr tr mem,
      bounded_by tight_bounds x -> bounded_by tight_bounds y -> length out = 40%nat ->
      (exists Rx, (FElem px x * Rx)%sep mem) -> (exists Ry, (FElem py y * Ry)%sep mem) ->
      (out$@pout * Rr)%sep mem ->
      WeakestPrecondition.call functions "fe25519_carry_add" tr mem [pout; px; py]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists out' : felem, Zmod.unsigned (feval out') = fadd (Zmod.unsigned (feval x)) (Zmod.unsigned (feval y))
            /\ bounded_by tight_bounds out' /\ (FElem pout out' * Rr)%sep mem').
  Proof.
    intros H pout px py x y out Rr tr mem Hx Hy Hl HRx HRy Hout.
    pose proof (call_binop_Z _ bin_carry_add fadd) as C1. specialize (C1 fz_add). specialize (C1 functions).
    pose proof (fe25519_carry_add_correct (ext_spec:=ext_spec) functions H) as C2.
    specialize (C1 C2 pout px py x y out Rr tr mem Hx Hy).
    specialize (C1 (eq_trans Hl (eq_sym size_40)) HRx HRy Hout). exact C1.
  Qed.

  Theorem fe25519_carry_sub_Z (functions : Interface.map.rep) :
    Interface.map.get functions "fe25519_carry_sub" = Some fe25519_carry_sub ->
    forall (pout px py : bits 32) (x y : felem) (out : list byte) Rr tr mem,
      bounded_by tight_bounds x -> bounded_by tight_bounds y -> length out = 40%nat ->
      (exists Rx, (FElem px x * Rx)%sep mem) -> (exists Ry, (FElem py y * Ry)%sep mem) ->
      (out$@pout * Rr)%sep mem ->
      WeakestPrecondition.call functions "fe25519_carry_sub" tr mem [pout; px; py]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists out' : felem, Zmod.unsigned (feval out') = fsub (Zmod.unsigned (feval x)) (Zmod.unsigned (feval y))
            /\ bounded_by tight_bounds out' /\ (FElem pout out' * Rr)%sep mem').
  Proof.
    intros H pout px py x y out Rr tr mem Hx Hy Hl HRx HRy Hout.
    pose proof (call_binop_Z _ bin_carry_sub fsub) as C1. specialize (C1 fz_sub). specialize (C1 functions).
    pose proof (fe25519_carry_sub_correct (ext_spec:=ext_spec) functions H) as C2.
    specialize (C1 C2 pout px py x y out Rr tr mem Hx Hy).
    specialize (C1 (eq_trans Hl (eq_sym size_40)) HRx HRy Hout). exact C1.
  Qed.

  Theorem fe25519_square_Z (functions : Interface.map.rep) :
    Interface.map.get functions "fe25519_square" = Some fe25519_square ->
    forall (pout px : bits 32) (x : felem) (out : list byte) Rr tr mem,
      bounded_by loose_bounds x -> length out = 40%nat ->
      (exists Rx, (FElem px x * Rx)%sep mem) ->
      (out$@pout * Rr)%sep mem ->
      WeakestPrecondition.call functions "fe25519_square" tr mem [pout; px]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists out' : felem, Zmod.unsigned (feval out') = fmul (Zmod.unsigned (feval x)) (Zmod.unsigned (feval x))
            /\ bounded_by tight_bounds out' /\ (FElem pout out' * Rr)%sep mem').
  Proof.
    intros H pout px x out Rr tr mem Hx Hl HRx Hout.
    pose proof (call_unop_Z _ un_square (fun a => fmul a a)) as C1. specialize (C1 square_model). specialize (C1 functions).
    pose proof (fe25519_square_correct (ext_spec:=ext_spec) functions H) as C2.
    specialize (C1 C2 pout px x out Rr tr mem Hx).
    specialize (C1 (eq_trans Hl (eq_sym size_40)) HRx Hout). exact C1.
  Qed.
End Calls.
