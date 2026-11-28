(** Jalon 4 : appels de [fe25519_to_bytes], [fe25519_from_bytes] et [fe25519_inv] énoncés avec le prédicat
    [Compilation2.FElem] (valeurs dans [Zmod M]) des fonctions dérivées par Rupicola, à partir des théorèmes du jalon 3. *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519.
From AizelinSBProofs Require Import Field25519Bridge Field25519Codec.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep25519.
Local Existing Instance frep25519_ok.

Local Notation F := (Zmod Specs.Field.M).
Local Notation FE := (Compilation2.FElem (Some tight_bounds)).
Local Notation FN := (Compilation2.FElem None).

Lemma length_Z_to_le n z : List.length (Z_to_le z n) = n.
Proof. revert z; induction n as [|n IH]; intros z; cbn; [reflexivity|]. f_equal. apply IH. Qed.

Local Open Scope bool_scope.
Local Open Scope list_scope.
Lemma leb_byte (b : byte) : (0 <=? byte.unsigned b) && (byte.unsigned b <=? 255) = true.
Proof. pose proof (byte.unsigned_range b). apply Bool.andb_true_iff; split; apply Z.leb_le; lia. Qed.

Lemma byte_bounds_25519 :
  ListDef.map (fun v : Z => Some {| ZRange.lower := 0; ZRange.upper := v |}) (UnsaturatedSolinas.prime_bytes_upperbound_list s)
  = repeat (Some {| ZRange.lower := 0; ZRange.upper := 255 |}) 31 ++ [Some {| ZRange.lower := 0; ZRange.upper := 127 |}].
Proof. vm_compute. reflexivity. Qed.

Lemma bytes_in_bounds_last (xs : list byte) (b : byte) : List.length xs = 31%nat -> byte.unsigned b <= 127 ->
  Field.bytes_in_bounds (xs ++ [b]).
Proof.
  intros Hl Hb.
  cbv [Field.bytes_in_bounds frep25519 UnsaturatedSolinas.field_representation Representation.frep Signature.field_representation].
  rewrite byte_bounds_25519.
  do 31 (destruct xs as [|? xs]; [discriminate|]). destruct xs; [|discriminate].
  cbv [COperationSpecifications.list_Z_bounded_by FoldBool.fold_andb_map repeat app ListDef.map ZRange.is_bounded_by_bool ZRange.lower ZRange.upper].
  rewrite !leb_byte. cbn [andb].
  rewrite Bool.andb_true_r, Bool.andb_true_iff, !Z.leb_le. pose proof (byte.unsigned_range b). lia.
Qed.


Section Calls.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.

  Lemma call_to_bytes functions : map.get functions "fe25519_to_bytes" = Some fe25519_to_bytes ->
    forall (pout px : bits 32) (x : F) (out : list byte) R tr m,
      (FE px x * array ptsto (bits.of_Z 32 1) pout out * R)%sep m -> List.length out = 32%nat ->
      WeakestPrecondition.call functions "fe25519_to_bytes" tr m [pout; px]
        (fun tr' m' rets => rets = [] /\ tr' = tr /\ exists bs,
           List.map byte.unsigned bs = Z_to_le (Zmod.unsigned x) 32 /\ List.length bs = 32%nat /\
           (FE px x * array ptsto (bits.of_Z 32 1) pout bs * R)%sep m').
  Proof.
    intros Hf pout px x out R tr m Hm Hl.
    cbv [Compilation2.FElem] in Hm. sepsimpl_hyps.
    eapply WeakestPreconditionProperties.Proper_call;
      [| eapply (fe25519_to_bytes_Z functions Hf pout px out x0 (Field.FElem px x0 * R)%sep tr m);
         [ecancel_assumption | exact Hl | eexists; ecancel_assumption | exact H1] ].
    intros tr' m' rets (-> & <- & bs & Hbs & Hm').
    split; [reflexivity|]. split; [reflexivity|]. exists bs.
    split; [rewrite Hbs; subst x; reflexivity|].
    split; [apply (f_equal (@List.length Z)) in Hbs; rewrite List.length_map, length_Z_to_le in Hbs; exact Hbs|].
    cbv [Compilation2.FElem]. sepsimpl. exists x0. sepsimpl; [assumption|assumption|ecancel_assumption].
  Qed.
  Lemma call_from_bytes functions : map.get functions "fe25519_from_bytes" = Some fe25519_from_bytes ->
    forall (pout px : bits 32) (y0 : F) (bs : list byte) R tr m,
      (FN pout y0 * array ptsto (bits.of_Z 32 1) px bs * R)%sep m -> List.length bs = 32%nat ->
      Field.bytes_in_bounds bs ->
      WeakestPrecondition.call functions "fe25519_from_bytes" tr m [pout; px]
        (fun tr' m' rets => rets = [] /\ tr' = tr /\ exists y : F,
           Zmod.unsigned y = le_to_Z (List.map byte.unsigned bs) mod Ed25519.p /\
           (FE pout y * array ptsto (bits.of_Z 32 1) px bs * R)%sep m').
  Proof.
    intros Hf pout px y0 bs R tr m Hm Hl Hb.
    cbv [Compilation2.FElem] in Hm. sepsimpl_hyps.
    seprewrite_in (felem_to_bytes pout x) H0.
    eapply WeakestPreconditionProperties.Proper_call;
      [| eapply (fe25519_from_bytes_Z functions Hf pout px (ws2bs (Z.to_nat (Memory.bytes_per_word 32)) (felem_to_list x)) bs
                   (array ptsto (bits.of_Z 32 1) px bs * R)%sep tr m);
         [eexists; ecancel_assumption | ecancel_assumption | | exact Hl | exact Hb] ].
    2: { rewrite ws2bs_length, felem_length. vm_compute. reflexivity. }
    intros tr' m' rets (-> & <- & X & HX & HbX & Hm').
    split; [reflexivity|]. split; [reflexivity|]. exists (feval X).
    split; [exact HX|].
    cbv [Compilation2.FElem]. sepsimpl. exists X. sepsimpl; [reflexivity|exact HbX|ecancel_assumption].
  Qed.
End Calls.
