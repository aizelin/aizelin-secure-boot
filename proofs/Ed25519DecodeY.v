(** Jalon 4 : [ge_decode_y] (ordonnée d'un point, RFC 8032 §5.1.3). *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Import Ed25519 Ed25519Code Sc25519Code.
From AizelinSBProofs Require Import Field25519Bridge Field25519Codec Ed25519Calls Ed25519DecodeZ Bytes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep25519.
Local Existing Instance frep25519_ok.

Local Notation F := (Zmod Specs.Field.M).
Local Notation FE := (Compilation2.FElem (Some tight_bounds)).
Local Notation FN := (Compilation2.FElem None).
Local Notation u := Zmod.unsigned.
Local Notation bytes p bs := (array ptsto (bits.of_Z 32 1) p bs).

Lemma array_last (p : bits 32) (xs : list byte) (b : byte) : List.length xs = 31%nat ->
  Lift1Prop.iff1 (bytes p (xs ++ [b])) (bytes p xs * ptsto (Zmod.add p (bits.of_Z 32 31)) b)%sep.
Proof.
  intros Hl. rewrite bytearray_append, Hl. cbn [array]. change (Z.of_nat 31) with 31.
  rewrite sep_emp_True_r. reflexivity.
Qed.

Lemma map_unsigned_inj (l1 l2 : list byte) : List.map byte.unsigned l1 = List.map byte.unsigned l2 -> l1 = l2.
Proof.
  revert l2; induction l1 as [|a l1 IH]; intros [|b l2] E; cbn in E; try discriminate; [reflexivity|].
  injection E as E1 E2. f_equal; [apply byte.unsigned_inj; exact E1 | apply IH; exact E2].
Qed.

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).

  Instance spec_of_ge_decode_y : spec_of "ge_decode_y" :=
    fnspec! "ge_decode_y" (pY ps pB : bits 32) / (s bB : list byte) (Y0 : F) R ~> ok sign,
    { requires tr mem := (FN pY Y0 * bytes ps s * bytes pB bB * R)%sep mem /\
        List.length s = 32%nat /\ List.length bB = 32%nat;
      ensures tr' mem' := tr' = tr /\
        let n := le_to_Z (List.map byte.unsigned s) in
        u sign = n / 2 ^ 255 /\ (u ok = 0 \/ u ok = 1) /\ (u ok = 1 <-> n mod 2 ^ 255 < Ed25519.p) /\
        exists (Y : F) (bB' : list byte), u Y = (n mod 2 ^ 255) mod Ed25519.p /\ List.length bB' = 32%nat /\
          (FE pY Y * bytes ps s * bytes pB bB' * R)%sep mem' }.

  Local Ltac ecancel_assumption ::= ecancel_assumption_impl.

  Lemma ge_decode_y_ok functions :
    map.get functions "ge_decode_y" = Some ge_decode_y ->
    map.get functions "fe25519_from_bytes" = Some fe25519_from_bytes ->
    map.get functions "fe25519_to_bytes" = Some fe25519_to_bytes ->
    spec_of_bytes_eq functions ->
    spec_of_ge_decode_y functions.
  Proof.
    intros Hf Hfb Htb Heq.
    intros pY ps pB s bB Y0 R tr mem (Hm & Hs & HbB).
    eapply start_func; [exact Hf|]. cbv match beta delta [WeakestPrecondition.func ge_decode_y].
    assert (Hsplit : exists s0 b31, s = s0 ++ [b31] /\ List.length s0 = 31%nat).
    { exists (firstn 31 s), (nth 31 s Byte.x00). split; [|rewrite List.length_firstn; lia].
      destruct s as [|b0 s]; [discriminate|]. do 31 (destruct s as [|? s]; [discriminate|]).
      destruct s; [reflexivity|discriminate]. }
    destruct Hsplit as (s0 & bt & -> & Hs0).
    seprewrite_in (array_last ps s0 bt Hs0) Hm.
    repeat straightline.
    match goal with a := Zmod.add ps _ |- _ => subst a end.
    match goal with v := Zmod.and _ _ |- _ => set (bm := byte_of_word v) in * end.
    seprewrite_in (iff1_sym (array_last ps s0 bm Hs0)) H.
    assert (Hbm : byte.unsigned bm = Z.land (byte.unsigned bt) 127).
    { subst bm v b31. rewrite byte.unsigned_of_Z. cbv [byte.wrap].
      rewrite bits.unsigned_and, !Zmod.unsigned_of_Z. change (127 mod 2 ^ 32) with 127.
      pose proof (byte.unsigned_range bt). rewrite (Z.mod_small (byte.unsigned bt)) by lia.
      rewrite Z.mod_small; [reflexivity|]. change 127 with (Z.ones 7). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound (byte.unsigned bt) (2 ^ 7) ltac:(lia)). lia. }
    eapply WeakestPreconditionProperties.Proper_call;
      [ | eapply (call_from_bytes functions Hfb pY ps Y0 (s0 ++ [bm]) (bytes pB bB * R)%sep) ].
    2: ecancel_assumption.
    2: (rewrite List.length_app, Hs0; reflexivity).
    2: { apply bytes_in_bounds_last; [exact Hs0|]. rewrite Hbm. pose proof (byte.unsigned_range bt).
         change (Z.land (byte.unsigned bt) 127) with (Z.land (byte.unsigned bt) (Z.ones 7)). rewrite Z.land_ones by lia.
         pose proof (Z.mod_pos_bound (byte.unsigned bt) (2 ^ 7) ltac:(lia)). change (2 ^ 7) with 128 in *. lia. }
    intros tr1 m1 rets1 (-> & -> & Y & HY & Hm1).
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call;
      [ | eapply (call_to_bytes functions Htb pB pY Y bB (bytes ps (s0 ++ [bm]) * R)%sep); [ecancel_assumption | exact HbB] ].
    intros tr2 m2 rets2 (-> & -> & bs2 & Hbs2 & Hl2 & Hm2).
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call;
      [ | eapply (Heq ps pB _ (s0 ++ [bm]) bs2 _ _ tr m2) ].
    2: { split; [ecancel_assumption|]. split; [ecancel_assumption|].
         rewrite List.length_app, Hs0, Hl2. split; reflexivity. }
    intros tr3 m3 rets3 (ok & -> & -> & -> & Hok01 & Hokiff).
    repeat straightline.
    seprewrite_in (array_last ps s0 bm Hs0) Hm2.
    repeat straightline.
    repeat match goal with a := Zmod.add ps _ |- _ => subst a end.
    replace (byte_of_word b31) with bt in H0 by (subst b31; symmetry; apply to_byte_of_byte_nowrap).
    seprewrite_in (iff1_sym (array_last ps s0 bt Hs0)) H0.
    repeat straightline.
    pose proof (bytes_range s0) as Hr0. pose proof (byte.unsigned_range bt) as Hbt.
    pose proof (top_byte_split (List.map byte.unsigned s0) (byte.unsigned bt) Hr0 ltac:(rewrite List.length_map; exact Hs0) Hbt)
      as (Htop1 & Htop2).
    rewrite List.map_app in *. cbn [List.map] in *. rewrite Hbm in HY.
    split.
    { subst sign b31. rewrite Zmod.unsigned_sru by (cbn; lia). change (u 7 mod 2 ^ Z.log2 32) with 7.
      rewrite <- Htop2. f_equal. rewrite Zmod.unsigned_of_Z, Z.mod_small by lia. reflexivity. }
    split; [exact Hok01|].
    split.
    { rewrite Hokiff, <- Htop1.
      rewrite <- (canonical_iff (List.map byte.unsigned s0 ++ [Z.land (byte.unsigned bt) 127])).
      - rewrite <- HY, <- Hbs2. split.
        + intros <-. rewrite List.map_app. cbn [List.map]. rewrite Hbm. reflexivity.
        + intros E. apply map_unsigned_inj. rewrite List.map_app. cbn [List.map]. rewrite Hbm. exact E.
      - apply Forall_app. split; [exact Hr0|]. constructor; [|constructor].
        change 127 with (Z.ones 7). rewrite Z.land_ones by lia.
        pose proof (Z.mod_pos_bound (byte.unsigned bt) (2 ^ 7) ltac:(lia)). change (2 ^ 7) with 128 in *. lia.
      - rewrite List.length_app, List.length_map, Hs0. reflexivity. }
    exists Y, bs2. split; [rewrite HY, Htop1; reflexivity|]. split; [exact Hl2|]. ecancel_assumption.
  Qed.
End Proofs.

#[global] Existing Instances spec_of_ge_decode_y.
