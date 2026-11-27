(** Jalon 3 : octets (de)codage et inversion du corps GF(2^255-19) de fiat-crypto, énoncés en termes de [spec/Ed25519.v]
    ([le_to_Z], [Z_to_le], [powmod], [finv]). *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Byte coqutil.Word.LittleEndianList.
Require Import bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.Map.SeparationLogic bedrock2.Array.
Require Import Rupicola.Lib.Api bedrock2.WeakestPreconditionProperties.
Require Import Crypto.Arithmetic.Core Crypto.Arithmetic.ModOps.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
Require Import Crypto.Bedrock.Group.AdditionChains.
Require Crypto.Bedrock.Field.Interface.Compilation2.
From AizelinSB Require Import Ed25519.
From AizelinSBProofs Require Import Field25519Bridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep25519.
Local Existing Instance frep25519_ok.

(** --- Entiers petit-boutistes --- *)
Lemma weight8 i : ModOps.weight 8 1 i = 2 ^ (8 * Z.of_nat i).
Proof.
  unfold ModOps.weight. rewrite Z.div_1_r, Z.opp_involutive. reflexivity.
Qed.

Lemma eval_le n : forall (w : nat -> Z) (c : Z) (xs : list Z),
  (forall i, w i = c * 2 ^ (8 * Z.of_nat i)) -> length xs = n ->
  Positional.eval w n xs = c * le_to_Z xs.
Proof.
  induction n as [|n IH]; intros w c xs Hw Hl.
  - destruct xs; [|discriminate]. cbn. unfold Positional.eval. cbn. lia.
  - destruct xs as [|x xs]; [discriminate|]. injection Hl as Hl.
    rewrite (Positional.eval_cons w n x xs Hl).
    rewrite (IH (fun i => w (S i)) (c * 256) xs); [ | | exact Hl ].
    + cbn [le_to_Z]. rewrite Hw. cbn. lia.
    + intros i. rewrite Hw. rewrite Nat2Z.inj_succ. replace (8 * Z.succ (Z.of_nat i)) with (8 + 8 * Z.of_nat i) by lia.
      rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. lia.
Qed.


Lemma Z_to_le_split n : forall z, List.map byte.unsigned (le_split n z) = Z_to_le z n.
Proof.
  induction n as [|n IH]; intros z; [reflexivity|].
  cbn [le_split Z_to_le List.map]. rewrite IH. f_equal.
  - rewrite byte.unsigned_of_Z. unfold byte.wrap. reflexivity.
  - f_equal. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

(** --- Appels --- *)
Section Calls2.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  #[local] Coercion Z.to_nat : Z >-> nat.

  Theorem fe25519_from_bytes_Z (functions : Interface.map.rep) :
    Interface.map.get functions "fe25519_from_bytes" = Some fe25519_from_bytes ->
    forall (pout px : bits 32) (out bs : list byte) Rr tr mem,
      (exists Ra, (array ptsto (bits.of_Z _ 1) px bs * Ra)%sep mem) -> (out$@pout * Rr)%sep mem ->
      length out = 40%nat -> length bs = 32%nat -> Field.bytes_in_bounds bs ->
      WeakestPrecondition.call functions "fe25519_from_bytes" tr mem [pout; px]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists X : felem, Zmod.unsigned (feval X) = le_to_Z (List.map byte.unsigned bs) mod Ed25519.p
            /\ bounded_by tight_bounds X /\ (FElem pout X * Rr)%sep mem').
  Proof.
    intros H pout px out bs Rr tr mem HRa Hout Hl Hlb Hb.
    pose proof (fe25519_from_bytes_correct functions H) as Hs.
    unfold spec_of_from_bytes in Hs.
    eapply WeakestPreconditionProperties.Proper_call; [ | eapply (Hs pout px out bs Rr tr mem); refine (conj HRa (conj Hout (conj _ Hb))); rewrite Hl; reflexivity ].
    intros tr' mem' rets (-> & -> & X & Hev & Hbd & Hm).
    split; [reflexivity|]. split; [reflexivity|]. exists X. split; [|split; assumption].
    rewrite Hev.
    replace (feval_bytes bs) with (Zmod.of_Z Specs.Field.M (Positional.eval (ModOps.weight 8 1) 32 (List.map byte.unsigned bs))) by reflexivity.
    rewrite Zmod.unsigned_of_Z.
    assert (E : Positional.eval (ModOps.weight 8 1) 32 (List.map byte.unsigned bs) = 1 * le_to_Z (List.map byte.unsigned bs)).
    { apply eval_le; [ intros i; rewrite weight8; lia | rewrite List.length_map; exact Hlb ]. }
    rewrite E, Z.mul_1_l. apply f_equal2; [reflexivity|]. exact M_is_p.
  Qed.

  Theorem fe25519_to_bytes_Z (functions : Interface.map.rep) :
    Interface.map.get functions "fe25519_to_bytes" = Some fe25519_to_bytes ->
    forall (pout px : bits 32) (out : list byte) (x : felem) Rr tr mem,
      (array ptsto (bits.of_Z _ 1) pout out * Rr)%sep mem -> length out = 32%nat ->
      (exists Ra, (FElem px x * Ra)%sep mem) -> bounded_by tight_bounds x ->
      WeakestPrecondition.call functions "fe25519_to_bytes" tr mem [pout; px]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists bs : list byte, List.map byte.unsigned bs = Z_to_le (Zmod.unsigned (feval x)) 32
            /\ (array ptsto (bits.of_Z _ 1) pout bs * Rr)%sep mem').
  Proof.
    intros H pout px out x Rr tr mem Hout Hl HRa Hb.
    pose proof (fe25519_to_bytes_correct functions H) as Hs.
    unfold spec_of_to_bytes in Hs.
    eapply WeakestPreconditionProperties.Proper_call; [ | eapply (Hs pout px out x Rr tr mem); refine (conj Hout (conj Hl (conj HRa Hb))) ].
    intros tr' mem' rets (-> & -> & Hm & _).
    split; [reflexivity|]. split; [reflexivity|].
    exists (le_split 32 (Zmod.unsigned (feval x))). split.
    - apply Z_to_le_split.
    - exact Hm.
  Qed.
End Calls2.

(** --- Inversion par exponentiation (chaîne d'additions de fiat) --- *)
Lemma p_nz : Ed25519.p <> 0.
Proof. vm_compute. discriminate. Qed.

Lemma powmod_pos_spec : forall e b, powmod_pos b e = b ^ Z.pos e mod Ed25519.p.
Proof.
  induction e as [e IH|e IH|]; intros b; cbn [powmod_pos].
  - rewrite IH. rewrite Pos2Z.inj_xI. replace (2 * Z.pos e + 1) with (Z.pos e + Z.pos e + 1) by lia.
    rewrite !Z.pow_add_r by lia. rewrite Z.pow_1_r.
    set (B := b ^ Z.pos e).
    rewrite (Z.mul_mod (((B mod Ed25519.p) * (B mod Ed25519.p)) mod Ed25519.p) b) by exact p_nz.
    rewrite (Z.mul_mod (B * B) b) by exact p_nz. rewrite (Z.mul_mod B B) by exact p_nz.
    rewrite !Z.mod_mod by exact p_nz. reflexivity.
  - rewrite IH. rewrite Pos2Z.inj_xO. replace (2 * Z.pos e) with (Z.pos e + Z.pos e) by lia.
    rewrite Z.pow_add_r by lia. rewrite (Z.mul_mod (b ^ Z.pos e) (b ^ Z.pos e)) by exact p_nz. reflexivity.
  - rewrite Z.pow_1_r. reflexivity.
Qed.

Lemma finv_spec a : finv a = a ^ (Ed25519.p - 2) mod Ed25519.p.
Proof.
  unfold finv. replace (Ed25519.p - 2) with (Z.pos (2 ^ 255 - 21)) by (vm_compute; reflexivity).
  cbn [powmod]. apply powmod_pos_spec.
Qed.

Section Inv.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.

  (** Inversion : [fe25519_inv] (exponentiation par la chaîne d'additions de fiat, [2^255-21]) calcule [finv]. *)
  Theorem fe25519_inv_Z (functions : Interface.map.rep) :
    Interface.map.get functions "fe25519_inv" = Some (AdditionChains.fe25519_inv (field_parameters:=field_parameters)) ->
    spec_of_UnOp un_square functions -> spec_of_BinOp bin_mul functions ->
    forall (sq_ptr x_ptr : bits 32) (sq x : Zmod Specs.Field.M) R tr mem,
      (Compilation2.FElem (Some tight_bounds) x_ptr x * Compilation2.FElem None sq_ptr sq * R)%sep mem ->
      WeakestPrecondition.call functions "fe25519_inv" tr mem [sq_ptr; x_ptr]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists y : Zmod Specs.Field.M, Zmod.unsigned y = finv (Zmod.unsigned x) /\
            (Compilation2.FElem (Some tight_bounds) x_ptr x * Compilation2.FElem (Some tight_bounds) sq_ptr y * R)%sep mem').
  Proof.
    intros H Hsq Hmul sq_ptr x_ptr sq x R tr mem Hpre.
    eapply WeakestPreconditionProperties.Proper_call; [ | eapply (fe25519_inv_correct_exp I functions H Hsq Hmul sq_ptr x_ptr sq x R tr mem Hpre) ].
    intros tr' mem' rets (-> & -> & Hm).
    split; [reflexivity|]. split; [reflexivity|].
    eexists. split; [ | exact Hm ].
    unfold AdditionChains.exp. rewrite Zmod.unsigned_pow_nonneg_r by (vm_compute; discriminate).
    rewrite finv_spec. f_equal; first [ exact M_is_p | (vm_compute; reflexivity) ].
  Qed.
End Inv.
