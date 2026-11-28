(** Bit [i] d'un entier petit-boutiste en mémoire : l'expression bedrock2 [(load1(pk + (i >> 3)) >> (i & 7)) & 1].
    Preuve reprise de [compile_sctestbit] de fiat-crypto ([Crypto.Bedrock.Group.ScalarMult.MontgomeryLadder]). *)
From Stdlib Require Import ZArith Lia List String Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Rupicola.Lib.Api.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Bits.
  Context {mem: map.map (bits 32) Byte.byte} {mem_ok: map.ok mem}.
  Context {locals: map.map String.string (bits 32)} {locals_ok: map.ok locals}.

  Lemma testbit_dexpr (xk xi : string) (m : mem) (l : locals) (pk i : bits 32) kb Rk :
    map.get l xk = Some pk -> map.get l xi = Some i ->
    (array ptsto (bits.of_Z 32 1) pk kb * Rk)%sep m ->
    Zmod.unsigned i < 8 * Z.of_nat (List.length kb) ->
    WeakestPrecondition.dexpr m l
      (expr.op bopname.and (expr.op bopname.sru (expr.load access_size.one
         (expr.op bopname.add (expr.var xk) (expr.op bopname.sru (expr.var xi) (expr.literal 3))))
         (expr.op bopname.and (expr.var xi) (expr.literal 7))) (expr.literal 1))
      (word.b2w (Z.testbit (le_combine kb) (Zmod.unsigned i))).
  Proof.
    intros Hpk Hi H Hlen.
    repeat straightline.
    repeat (eexists; split; repeat straightline'; eauto); cbn [Semantics.interp_binop Semantics.slu Semantics.sru Semantics.srs Semantics.ltu Semantics.lts].
    eapply load_one_of_sep.
    unshelve (
    let Hrw := open_constr:(@bytearray_index_inbounds _ _ _ _ _ _ _ _ : Lift1Prop.iff1 _ _) in
    seprewrite0_in Hrw H; ecancel_assumption).
    all : cycle 1.
    all: try eapply Zmod.unsigned_inj.
    all: unfold word.b2w.
    all: subst_lets_in_goal; subst.
    all : repeat rewrite ?word.unsigned_b2w, ?bits.unsigned_of_Z, ?bits.unsigned_and, ?Zmod.unsigned_sru.
    all : rewrite ?Z.mod_small.
    all : change 7 with (Z.ones 3); change 1 with (Z.ones 1); rewrite ?Z.land_ones.
    all : rewrite ?Z.shiftr_div_pow2; change (2^3) with 8; change (2^1) with 2.
    all : rewrite <-?hd_skipn_nth_default.
    1: rewrite <-Z.testbit_spec'; f_equal.
    1: setoid_rewrite Z2Nat.inj_div.
    all : try match goal with |- 0 <= byte.unsigned ?x < _ => epose proof byte.unsigned_range x end.
    all : try (cbn in *; Lia.lia).
    all : try (rewrite (Z.mod_small (Z.ones 3)) by (cbn; Lia.lia);
               rewrite Z.land_ones by Lia.lia;
               match goal with |- 0 <= ?a mod 2 ^ 3 < _ => pose proof Z.mod_pos_bound a (2 ^ 3) ltac:(Lia.lia) end;
               cbn; Lia.lia).
    all : try (case Z.testbit; cbn; Lia.lia).
    rewrite <-(LittleEndianList.split_le_combine kb) at 2.
    2: apply (bits.unsigned_range i); lia.
    pose proof (bits.unsigned_range i ltac:(lia)) as Hr. pose proof (Z.mod_pos_bound (Zmod.unsigned i) 8 ltac:(lia)) as Hm.
    rewrite LittleEndianList.nth_default_le_split
      by (apply Nat.Div0.div_lt_upper_bound; change (Z.to_nat 8) with 8%nat; lia).
    rewrite byte.unsigned_of_Z. cbv [byte.wrap].
    rewrite <- Z.land_ones by lia. rewrite Z.land_spec, Z.ones_spec_low by lia. rewrite Bool.andb_true_r.
    rewrite Z.shiftr_spec by lia. f_equal.
    rewrite Nat2Z.inj_div, Z2Nat.id by lia. change (Z.of_nat (Z.to_nat 8)) with 8.
    pose proof (Z.div_mod (Zmod.unsigned i) 8 ltac:(lia)). lia.
  Qed.
  Lemma testbit_dexpr_Z (xk xi : string) (m : mem) (l : locals) (pk i : bits 32) kb Rk :
    map.get l xk = Some pk -> map.get l xi = Some i ->
    (array ptsto (bits.of_Z 32 1) pk kb * Rk)%sep m ->
    Zmod.unsigned i < 8 * Z.of_nat (List.length kb) ->
    WeakestPrecondition.dexpr m l
      (expr.op bopname.and (expr.op bopname.sru (expr.load access_size.one
         (expr.op bopname.add (expr.var xk) (expr.op bopname.sru (expr.var xi) (expr.literal 3))))
         (expr.op bopname.and (expr.var xi) (expr.literal 7))) (expr.literal 1))
      (bits.of_Z 32 (Z.b2z (Z.testbit (le_combine kb) (Zmod.unsigned i)))).
  Proof. exact (testbit_dexpr xk xi m l pk i kb Rk). Qed.
End Bits.
