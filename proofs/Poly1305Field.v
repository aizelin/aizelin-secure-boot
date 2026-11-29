(** Jalon 1 : opérations du corps GF(2^130-5) de fiat-crypto (bedrock2, 32 bits), relues en termes de [Z]. Même schéma que
    [Field25519Bridge.v] / [Field25519Codec.v]. *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.Map.SeparationLogic bedrock2.Array.
Require Import Rupicola.Lib.Api bedrock2.WeakestPreconditionProperties.
Require Import Crypto.Arithmetic.Core Crypto.Arithmetic.ModOps.
Require Import Crypto.Bedrock.Specs.Field.
From AizelinSBProofs Require Import Field1305Gen.

From AizelinSB Require Import ChaCha20 Poly1305.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep1305.
Local Existing Instance frep1305_ok.

Lemma M_is_p : Specs.Field.M = p1305.
Proof. vm_compute. reflexivity. Qed.

Lemma fz_add (a b : Zmod Specs.Field.M) : Zmod.unsigned (a + b)%Zmod = (Zmod.unsigned a + Zmod.unsigned b) mod p1305.
Proof. rewrite Zmod.unsigned_add. f_equal; exact M_is_p. Qed.
Lemma fz_mul (a b : Zmod Specs.Field.M) : Zmod.unsigned (a * b)%Zmod = (Zmod.unsigned a * Zmod.unsigned b) mod p1305.
Proof. rewrite Zmod.unsigned_mul. f_equal; exact M_is_p. Qed.

Lemma size_20 : Z.to_nat felem_size_in_bytes = 20%nat.
Proof. vm_compute. reflexivity. Qed.
Lemma size_17 : encoded_felem_size_in_bytes = 17%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma weight8 i : ModOps.weight 8 1 i = 2 ^ (8 * Z.of_nat i).
Proof. unfold ModOps.weight. rewrite Z.div_1_r, Z.opp_involutive. reflexivity. Qed.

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

#[local] Coercion Z.to_nat : Z >-> nat.
Section Calls.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.

  Theorem fe1305_from_bytes_Z (functions : Interface.map.rep) :
    Interface.map.get functions "fe1305_from_bytes" = Some fe1305_from_bytes ->
    forall (pout px : bits 32) (out bs : list byte) Rr tr mem,
      (exists Ra, (array ptsto (bits.of_Z _ 1) px bs * Ra)%sep mem) -> (out$@pout * Rr)%sep mem ->
      length out = 20%nat -> length bs = 17%nat -> Field.bytes_in_bounds bs ->
      WeakestPrecondition.call functions "fe1305_from_bytes" tr mem [pout; px]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists X : felem, Zmod.unsigned (feval X) = le_to_Z (List.map byte.unsigned bs) mod p1305
            /\ bounded_by tight_bounds X /\ (FElem pout X * Rr)%sep mem').
  Proof.
    intros H pout px out bs Rr tr mem HRa Hout Hl Hlb Hb.
    pose proof (fe1305_from_bytes_correct functions H) as Hs.
    unfold spec_of_from_bytes in Hs.
    eapply WeakestPreconditionProperties.Proper_call; [ | eapply (Hs pout px out bs Rr tr mem); refine (conj HRa (conj Hout (conj _ Hb))); rewrite Hl; reflexivity ].
    intros tr' mem' rets (-> & -> & X & Hev & Hbd & Hm).
    split; [reflexivity|]. split; [reflexivity|]. exists X. split; [|split; assumption].
    rewrite Hev.
    replace (feval_bytes bs) with (Zmod.of_Z Specs.Field.M (Positional.eval (ModOps.weight 8 1) 17 (List.map byte.unsigned bs))) by reflexivity.
    rewrite Zmod.unsigned_of_Z.
    assert (E : Positional.eval (ModOps.weight 8 1) 17 (List.map byte.unsigned bs) = 1 * le_to_Z (List.map byte.unsigned bs)).
    { apply eval_le; [ intros i; rewrite weight8; lia | rewrite List.length_map; exact Hlb ]. }
    rewrite E, Z.mul_1_l. apply f_equal2; [reflexivity|]. exact M_is_p.
  Qed.

  Theorem fe1305_to_bytes_Z (functions : Interface.map.rep) :
    Interface.map.get functions "fe1305_to_bytes" = Some fe1305_to_bytes ->
    forall (pout px : bits 32) (out : list byte) (x : felem) Rr tr mem,
      (array ptsto (bits.of_Z _ 1) pout out * Rr)%sep mem -> length out = 17%nat ->
      (exists Ra, (FElem px x * Ra)%sep mem) -> bounded_by tight_bounds x ->
      WeakestPrecondition.call functions "fe1305_to_bytes" tr mem [pout; px]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists bs : list byte, List.map byte.unsigned bs = Z_to_le (Zmod.unsigned (feval x)) 17
            /\ (array ptsto (bits.of_Z _ 1) pout bs * Rr)%sep mem' /\ Field.bytes_in_bounds bs).
  Proof.
    intros H pout px out x Rr tr mem Hout Hl HRa Hb.
    pose proof (fe1305_to_bytes_correct functions H) as Hs.
    unfold spec_of_to_bytes in Hs.
    eapply WeakestPreconditionProperties.Proper_call; [ | eapply (Hs pout px out x Rr tr mem); refine (conj Hout (conj _ (conj HRa Hb))); rewrite Hl; symmetry; exact size_17 ].
    intros tr' mem' rets (-> & -> & Hm & Hbb).
    split; [reflexivity|]. split; [reflexivity|].
    exists (le_split encoded_felem_size_in_bytes (Zmod.unsigned (feval x))). split; [|exact (conj Hm Hbb)].
    rewrite size_17. apply Z_to_le_split.
  Qed.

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

  Theorem fe1305_mul_Z (functions : Interface.map.rep) :
    Interface.map.get functions "fe1305_mul" = Some fe1305_mul ->
    forall (pout px py : bits 32) (x y : felem) (out : list byte) Rr tr mem,
      bounded_by loose_bounds x -> bounded_by loose_bounds y -> length out = 20%nat ->
      (exists Rx, (FElem px x * Rx)%sep mem) -> (exists Ry, (FElem py y * Ry)%sep mem) ->
      (out$@pout * Rr)%sep mem ->
      WeakestPrecondition.call functions "fe1305_mul" tr mem [pout; px; py]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists out' : felem, Zmod.unsigned (feval out') = (Zmod.unsigned (feval x) * Zmod.unsigned (feval y)) mod p1305
            /\ bounded_by tight_bounds out' /\ (FElem pout out' * Rr)%sep mem').
  Proof.
    intros H pout px py x y out Rr tr mem Hx Hy Hl HRx HRy Hout.
    pose proof (call_binop_Z _ bin_mul (fun a b => (a * b) mod p1305)) as C1. specialize (C1 fz_mul). specialize (C1 functions).
    pose proof (fe1305_mul_correct (ext_spec:=ext_spec) functions H) as C2.
    specialize (C1 C2 pout px py x y out Rr tr mem Hx Hy).
    specialize (C1 (eq_trans Hl (eq_sym size_20)) HRx HRy Hout). exact C1.
  Qed.

  Theorem fe1305_carry_add_Z (functions : Interface.map.rep) :
    Interface.map.get functions "fe1305_carry_add" = Some fe1305_carry_add ->
    forall (pout px py : bits 32) (x y : felem) (out : list byte) Rr tr mem,
      bounded_by tight_bounds x -> bounded_by tight_bounds y -> length out = 20%nat ->
      (exists Rx, (FElem px x * Rx)%sep mem) -> (exists Ry, (FElem py y * Ry)%sep mem) ->
      (out$@pout * Rr)%sep mem ->
      WeakestPrecondition.call functions "fe1305_carry_add" tr mem [pout; px; py]
        (fun tr' mem' rets => rets = [] /\ tr = tr' /\
          exists out' : felem, Zmod.unsigned (feval out') = (Zmod.unsigned (feval x) + Zmod.unsigned (feval y)) mod p1305
            /\ bounded_by tight_bounds out' /\ (FElem pout out' * Rr)%sep mem').
  Proof.
    intros H pout px py x y out Rr tr mem Hx Hy Hl HRx HRy Hout.
    pose proof (call_binop_Z _ bin_carry_add (fun a b => (a + b) mod p1305)) as C1. specialize (C1 fz_add). specialize (C1 functions).
    pose proof (fe1305_carry_add_correct (ext_spec:=ext_spec) functions H) as C2.
    specialize (C1 C2 pout px py x y out Rr tr mem Hx Hy).
    specialize (C1 (eq_trans Hl (eq_sym size_20)) HRx HRy Hout). exact C1.
  Qed.
End Calls.

(** Un bloc de 17 octets dont le dernier est <= 3 respecte les bornes de [fe1305_from_bytes]. *)
Lemma bytes_in_bounds_17 (bs : list byte) :
  length bs = 17%nat -> byte.unsigned (nth 16 bs Byte.x00) <= 3 -> Field.bytes_in_bounds bs.
Proof.
  intros Hl H3.
  do 17 (destruct bs as [|?b bs]; [cbn in Hl; discriminate|]). destruct bs; [|cbn in Hl; discriminate].
  cbn [nth] in H3.
  cbv [Field.bytes_in_bounds frep1305 UnsaturatedSolinas.field_representation].
  cbn -[Z.pow Z.le byte.unsigned UnsaturatedSolinas.prime_bytes_upperbound_list].
  assert (E : UnsaturatedSolinas.prime_bytes_upperbound_list s = [255;255;255;255;255;255;255;255;255;255;255;255;255;255;255;255;3]) by (vm_compute; reflexivity).
  rewrite E. cbv [COperationSpecifications.list_Z_bounded_by]. cbn.
  pose proof (byte.unsigned_range b); pose proof (byte.unsigned_range b0); pose proof (byte.unsigned_range b1);
  pose proof (byte.unsigned_range b2); pose proof (byte.unsigned_range b3); pose proof (byte.unsigned_range b4);
  pose proof (byte.unsigned_range b5); pose proof (byte.unsigned_range b6); pose proof (byte.unsigned_range b7);
  pose proof (byte.unsigned_range b8); pose proof (byte.unsigned_range b9); pose proof (byte.unsigned_range b10);
  pose proof (byte.unsigned_range b11); pose proof (byte.unsigned_range b12); pose proof (byte.unsigned_range b13);
  pose proof (byte.unsigned_range b14); pose proof (byte.unsigned_range b15).
  change (2^8) with 256 in *.
  rewrite !Bool.andb_true_iff, !Z.leb_le.
  repeat split; try lia.
Qed.

(** Valeur du bloc de 17 octets : [bloc + 2^(8 n)]. *)
Lemma le_to_Z_app xs ys : le_to_Z (xs ++ ys) = le_to_Z xs + 2 ^ (8 * Z.of_nat (length xs)) * le_to_Z ys.
Proof.
  induction xs as [|x xs IH]; cbn [le_to_Z app length].
  - cbn. lia.
  - rewrite IH. replace (8 * Z.of_nat (S (length xs))) with (8 + 8 * Z.of_nat (length xs)) by lia.
    rewrite Z.pow_add_r by lia. change (2^8) with 256. lia.
Qed.

Lemma le_to_Z_zeros n : le_to_Z (repeat 0 n) = 0.
Proof. induction n; cbn [repeat le_to_Z]; [reflexivity | lia]. Qed.

Lemma pad_value (blk : list byte) :
  le_to_Z (List.map byte.unsigned (blk ++ Byte.x01 :: repeat Byte.x00 (16 - length blk)))
  = block_value (List.map byte.unsigned blk).
Proof.
  rewrite List.map_app, le_to_Z_app. cbn [List.map le_to_Z].
  assert (E : List.map byte.unsigned (repeat Byte.x00 (16 - length blk)) = repeat 0 (16 - length blk)).
  { induction (16 - length blk)%nat; [reflexivity | cbn [repeat List.map]; rewrite IHn; reflexivity]. }
  rewrite E, le_to_Z_zeros. unfold block_value. rewrite List.length_map. change (byte.unsigned Byte.x01) with 1. lia.
Qed.
