(** Jalon 5.1 : [sc_check] ([src/verify/Verify5Code.v]) rend 1 si et seulement si l'entier petit-boutiste de 32 octets
    est strictement inférieur à ℓ ; pont entre huit mots de 32 bits et 32 octets. *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import bedrock2.Syntax bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.WeakestPreconditionProperties.
Require Import bedrock2.FE310CSemantics.
From coqutil.Tactics Require Import Tactics letexists.
Require Import bedrock2.ProgramLogic bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Scalars bedrock2.Array bedrock2.ArrayCasts.
From AizelinSB Require Import Ed25519 Sc25519Code Verify5Code.
From AizelinSBProofs Require Import Sc25519 Bytes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Notation u := Zmod.unsigned.
Local Notation word := (bits 32).
Local Notation "a .+ n" := (Zmod.add a (bits.of_Z 32 n)) (at level 50, left associativity).

(** Octets petit-boutistes d'une liste de mots de 32 bits. *)
Definition lbs (ws : list word) : list byte := flat_map (fun w => le_split 4 (u w)) ws.

Lemma length_lbs ws : List.length (lbs ws) = (4 * List.length ws)%nat.
Proof.
  induction ws as [|w ws IH]; [reflexivity|]. cbn [lbs flat_map]. rewrite List.length_app, length_le_split. cbn [List.length]. unfold lbs in IH. lia.
Qed.

Lemma land_ones_shiftl k b : 0 <= k -> Z.land (Z.ones k) (Z.shiftl b k) = 0.
Proof.
  intros Hk. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.ltb_spec n k) as [H|H].
  - rewrite Z.shiftl_spec_low by lia. apply Bool.andb_false_r.
  - rewrite Z.ones_spec_high by lia. reflexivity.
Qed.

Lemma lor_shiftl_add a b k : 0 <= k -> 0 <= a < 2 ^ k -> Z.lor a (Z.shiftl b k) = a + 2 ^ k * b.
Proof.
  intros Hk Ha.
  assert (Hl : Z.land a (Z.shiftl b k) = 0).
  { replace a with (Z.land a (Z.ones k)) at 1 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
    rewrite <- Z.land_assoc, land_ones_shiftl by lia. apply Z.land_0_r. }
  rewrite <- (Z.lxor_lor _ _ Hl), <- (Z.add_nocarry_lxor _ _ Hl).
  rewrite Z.shiftl_mul_pow2 by lia. lia.
Qed.

Lemma le_combine_lbs ws : le_combine (lbs ws) = valw ws.
Proof.
  induction ws as [|w ws IH]; [reflexivity|].
  cbn [lbs flat_map]. fold (lbs ws). cbn [valw fold_right]. fold (valw ws).
  rewrite le_combine_app, length_le_split, IH, le_combine_split.
  pose proof (bits.unsigned_range w ltac:(lia)) as Hw.
  change (Z.of_nat 4 * 8) with 32. rewrite (Z.mod_small (u w)) by lia.
  rewrite lor_shiftl_add by lia. reflexivity.
Qed.

Section Bridge.
Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.

Lemma merge_step (p : word) (xs ys : list byte) (n : Z) :
  List.length xs = Z.to_nat n -> 0 <= n < 2 ^ 32 ->
  Lift1Prop.iff1 (sep (array ptsto (bits.of_Z 32 1) p xs) (array ptsto (bits.of_Z 32 1) (p .+ n) ys))
                 (array ptsto (bits.of_Z 32 1) p (xs ++ ys)).
Proof.
  intros Hl Hn. apply bytearray_index_merge. rewrite Zmod.unsigned_of_Z, Z.mod_small by lia. lia.
Qed.

Lemma limbs_bytes (p r0 r1 r2 r3 r4 r5 r6 r7 : word) :
  Lift1Prop.iff1
    (scalar32 p r0 * scalar32 (p .+ 4) r1 * scalar32 (p .+ 8) r2 * scalar32 (p .+ 12) r3 * scalar32 (p .+ 16) r4
     * scalar32 (p .+ 20) r5 * scalar32 (p .+ 24) r6 * scalar32 (p .+ 28) r7)%sep
    (array ptsto (bits.of_Z 32 1) p (lbs [r0; r1; r2; r3; r4; r5; r6; r7])).
Proof.
  cbv [scalar32 truncated_word].
  rewrite !bytes_of_truncated_scalar.
  change (Memory.bytes_per access_size.four) with 4%nat.
  cbv [lbs flat_map]. rewrite !app_nil_r.
  pose proof (length_le_split 4 (u r0)) as L0. pose proof (length_le_split 4 (u r1)) as L1.
  pose proof (length_le_split 4 (u r2)) as L2. pose proof (length_le_split 4 (u r3)) as L3.
  pose proof (length_le_split 4 (u r4)) as L4. pose proof (length_le_split 4 (u r5)) as L5.
  pose proof (length_le_split 4 (u r6)) as L6.
  rewrite (merge_step p _ _ 4) by (try rewrite L0; lia).
  rewrite (merge_step p _ _ 8) by (try rewrite List.length_app, L0, L1; lia).
  rewrite (merge_step p _ _ 12) by (try rewrite !List.length_app, L0, L1, L2; lia).
  rewrite (merge_step p _ _ 16) by (try rewrite !List.length_app, L0, L1, L2, L3; lia).
  rewrite (merge_step p _ _ 20) by (try rewrite !List.length_app, L0, L1, L2, L3, L4; lia).
  rewrite (merge_step p _ _ 24) by (try rewrite !List.length_app, L0, L1, L2, L3, L4, L5; lia).
  rewrite (merge_step p _ _ 28) by (try rewrite !List.length_app, L0, L1, L2, L3, L4, L5, L6; lia).
  rewrite <- !app_assoc. reflexivity.
Qed.

End Bridge.

Section Proofs.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {ext_spec: Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.

  Instance spec_of_sc_check : spec_of "sc_check" :=
    fnspec! "sc_check" (pr ps : word) / (r0 r1 r2 r3 r4 r5 r6 r7 : word) (hb : list byte) R ~> ok,
    { requires tr mem :=
        (scalar32 pr r0 * scalar32 (pr .+ 4) r1 * scalar32 (pr .+ 8) r2 * scalar32 (pr .+ 12) r3
         * scalar32 (pr .+ 16) r4 * scalar32 (pr .+ 20) r5 * scalar32 (pr .+ 24) r6 * scalar32 (pr .+ 28) r7
         * array ptsto (bits.of_Z 32 1) ps hb * R)%sep mem /\ List.length hb = 32%nat;
      ensures tr' mem' := tr' = tr /\ (u ok = 0 \/ u ok = 1) /\ (u ok = 1 <-> le_combine hb < L) /\
        exists s0 s1 s2 s3 s4 s5 s6 s7 : word,
        (scalar32 pr s0 * scalar32 (pr .+ 4) s1 * scalar32 (pr .+ 8) s2 * scalar32 (pr .+ 12) s3
         * scalar32 (pr .+ 16) s4 * scalar32 (pr .+ 20) s5 * scalar32 (pr .+ 24) s6 * scalar32 (pr .+ 28) s7
         * array ptsto (bits.of_Z 32 1) ps hb * R)%sep mem' }.

  Ltac unlet := repeat match goal with x := _ |- _ => subst x end.

  Lemma mod_id_iff x : 0 <= x -> x mod L = x <-> x < L.
  Proof.
    intros Hx. pose proof L_pos as HL. split.
    - intros H. pose proof (Z.mod_pos_bound x L HL). lia.
    - intros H. apply Z.mod_small. lia.
  Qed.

  Lemma sc_check_ok functions :
    map.get functions "sc_check" = Some sc_check ->
    spec_of_sc_reduce functions -> spec_of_bytes_eq functions ->
    spec_of_sc_check functions.
  Proof.
    intros Hf Hred Heq.
    intros pr ps r0 r1 r2 r3 r4 r5 r6 r7 hb R tr m0 (Hm & Hlen).
    eapply start_func; [exact Hf|]. cbv match beta delta [WeakestPrecondition.func sc_check].
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call;
      [ | eapply (Hred pr ps _ r0 r1 r2 r3 r4 r5 r6 r7 hb _ tr m0) ].
    2: { unlet. split; [ecancel_assumption|]. rewrite Zmod.unsigned_of_Z, Hlen. split; first [reflexivity | (vm_compute; reflexivity)]. }
    intros tr1 m1 rets1 (-> & -> & s0 & s1 & s2 & s3 & s4 & s5 & s6 & s7 & Hv & Hm1).
    repeat straightline.
    pose proof Hm1 as Hm1'.
    seprewrite_in (limbs_bytes pr s0 s1 s2 s3 s4 s5 s6 s7) Hm1'.
    eapply WeakestPreconditionProperties.Proper_call;
      [ | eapply (Heq pr ps _ (lbs [s0; s1; s2; s3; s4; s5; s6; s7]) hb _ _ tr m1) ].
    2: { unlet. split; [ecancel_assumption|]. split; [ecancel_assumption|].
         rewrite Zmod.unsigned_of_Z, length_lbs, Hlen. cbn [List.length]. split; reflexivity. }
    intros tr3 m3 rets3 (ok & -> & -> & -> & Hok01 & Hokiff).
    repeat straightline.
    split; [exact Hok01|]. split.
    - rewrite Hokiff. assert (Hlb : List.length (lbs [s0; s1; s2; s3; s4; s5; s6; s7]) = 32%nat) by (rewrite length_lbs; reflexivity).
      pose proof (proj1 (le_combine_bound hb)) as Hb.
      rewrite <- (mod_id_iff (le_combine hb)) by lia.
      split.
      + intros E. rewrite <- (le_combine_lbs [s0; s1; s2; s3; s4; s5; s6; s7]) in Hv. rewrite E in Hv. symmetry. exact Hv.
      + intros E. apply le_combine_inj; [rewrite Hlb, Hlen; reflexivity|].
        rewrite le_combine_lbs, Hv. exact E.
    - exists s0, s1, s2, s3, s4, s5, s6, s7. ecancel_assumption.
  Qed.
End Proofs.

#[global] Existing Instances spec_of_sc_check.

Print Assumptions sc_check_ok.
Print Assumptions le_combine_lbs.
Print Assumptions limbs_bytes.
