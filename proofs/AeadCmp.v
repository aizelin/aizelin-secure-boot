(** Jalon 1 (AEAD) : comparaison de deux tampons de [n] octets sans branche sur les données (ouverture). *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import bedrock2.Syntax bedrock2.NotationsCustomEntry bedrock2.ProgramLogic.
Require Import bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.Map.SeparationLogic bedrock2.Array.
Require Import bedrock2.Scalars bedrock2.Loops bedrock2.ZnWords.
Require Import Rupicola.Lib.Api bedrock2.WeakestPreconditionProperties.
Require Import Crypto.Bedrock.Specs.Field.
From AizelinSBProofs Require Import Field1305Gen Poly1305Field ArrByte PolyLoop Poly1305Lists Poly1305Code AeadCode.
From AizelinSB Require Import ChaCha20 Poly1305.
Import ListNotations.
Import Syntax Syntax.Coercions NotationsCustomEntry ProgramLogic.Coercions.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep1305.
Local Existing Instance frep1305_ok.

Fixpoint cmpl (P Q : list Z) : Z :=
  match P, Q with x :: P', y :: Q' => Z.lor (Z.lxor x y) (cmpl P' Q') | _, _ => 0 end.

Lemma cmpl_snoc P Q x y : length P = length Q -> cmpl (P ++ [x]) (Q ++ [y]) = Z.lor (cmpl P Q) (Z.lxor x y).
Proof.
  revert Q. induction P as [|u P IH]; intros [|v Q] H; cbn in H; try lia.
  - cbn [app cmpl]. rewrite Z.lor_0_r. rewrite Z.lor_0_l. reflexivity.
  - cbn [app cmpl]. rewrite IH by lia. apply Z.lor_assoc.
Qed.

Lemma cmpl_zero P Q : length P = length Q -> cmpl P Q = 0 <-> P = Q.
Proof.
  revert Q. induction P as [|u P IH]; intros [|v Q] H; cbn in H; try lia.
  - cbn. tauto.
  - cbn [cmpl]. rewrite Z.lor_eq_0_iff, Z.lxor_eq_0_iff, IH by lia.
    split; [intros [-> ->]; reflexivity | intro E; injection E; intros; subst; auto].
Qed.

(** [c := OR_i (a[i] ^ b[i])] pour [i < n] ; [c = 0] ssi les [n] octets sont égaux. *)
Definition ctcmp_fn : string * func :=
  ("p1305_ctcmp", (["a"; "b"; "n"], ["c"], bedrock_func_body:(
    c = $0;
    t = $0;
    while (t < n) {
      c = c | (load1(a + t) ^ load1(b + t));
      t = t + $1
    }))).

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).

  Ltac getl := first [ apply map.get_put_same | (rewrite map.get_put_diff by discriminate; getl) ].
  Ltac bnd2 := rewrite Zmod.unsigned_of_Z_small by (split; [lia | change (2^32) with 4294967296; lia]); lia.
  Ltac evx2 := repeat first
    [ (eexists; split; [getl|])
    | (eexists; split; [ cbn [interp_binop]; erewrite arr_load; [reflexivity | ecancel_assumption | bnd2] | ]) ].

  Theorem ctcmp_ok (functions : Interface.map.rep) :
    Interface.map.get functions "p1305_ctcmp" = Some (snd ctcmp_fn) ->
    forall (pa pb n : bits 32) (ablk bblk : list Init.Byte.byte) R tr mem,
      (arr pa ablk * (arr pb bblk * R))%sep mem ->
      Zmod.unsigned n = Z.of_nat (length ablk) -> length ablk = length bblk ->
      WeakestPrecondition.call functions "p1305_ctcmp" tr mem [pa; pb; n]
        (fun tr' mem' rets => tr' = tr /\ (arr pa ablk * (arr pb bblk * R))%sep mem' /\
          exists c, rets = [c] /\ Zmod.unsigned c = cmpl (List.map byte.unsigned ablk) (List.map byte.unsigned bblk)).
  Proof.
    intros Hf pa pb n ablk bblk R tr mem Hm Hn Hab.
    unfold Semantics.call. do 3 eexists. split; [exact Hf|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    repeat straightline.
    set (N := length ablk) in *.
    set (A := List.map byte.unsigned ablk). set (B := List.map byte.unsigned bblk).
    assert (HN : Z.of_nat N < 2 ^ 32) by (pose proof (Zmod.unsigned_range n); change (2^32) with 4294967296 in *; lia).
    assert (HlA : length A = N) by (subst A; rewrite length_map; lia).
    assert (HlB : length B = N) by (subst B; rewrite length_map; lia).
    set (l0' := #{ "a" => pa; "b" => pb; "n" => n }#).
    change l0 with (lc l0' 0 c).
    match goal with |- WeakestPrecondition.cmd _ (cmd.while _ ?cc) _ _ _ _ => set (body := cc) end.
    set (Inv := fun (j : nat) (cv : bits 32) (m : map.rep) =>
      (Zmod.unsigned cv = cmpl (firstn j A) (firstn j B) /\ (arr pa ablk * (arr pb bblk * R))%sep m)).
    assert (Hstep : forall j cv m tr0, (j < N)%nat -> Inv j cv m ->
      WeakestPrecondition.cmd functions body tr0 m (lc l0' j cv)
        (fun tr' m' l' => tr' = tr0 /\ exists cv', l' = lc l0' (S j) cv' /\ Inv (S j) cv' m')).
    {
      intros j cv m0 tr0 Hj [Hcv Hm0]. subst body. unfold lc. repeat straightline.
      eexists. split.
      { cbv [WeakestPrecondition.dexpr WeakestPrecondition.expr WeakestPrecondition.expr_body WeakestPrecondition.load WeakestPrecondition.get WeakestPrecondition.literal dlet.dlet].
        cbv [l0']. evx2. reflexivity. }
      repeat straightline.
      assert (Hidx : Z.to_nat (Zmod.unsigned (Zmod.of_Z (2^32) (Z.of_nat j))) = j).
      { rewrite Zmod.unsigned_of_Z_small by (split; [lia | change (2^32) with 4294967296; lia]). apply Nat2Z.id. }
      assert (HAj : (j < length A)%nat) by lia.
      assert (HBj : (j < length B)%nat) by lia.
      assert (HxA : nth j A 0 = byte.unsigned (nth j ablk Byte.x00)) by (subst A; rewrite (nth_indep _ 0 (byte.unsigned Byte.x00)) by (rewrite length_map; lia); rewrite map_nth; reflexivity).
      assert (HxB : nth j B 0 = byte.unsigned (nth j bblk Byte.x00)) by (subst B; rewrite (nth_indep _ 0 (byte.unsigned Byte.x00)) by (rewrite length_map; lia); rewrite map_nth; reflexivity).
      eexists. split.
      { subst l0 l t. rewrite Hidx. rewrite put_cc_t. f_equal. rewrite <- (Zmod.of_Z_add (Z.of_nat j) 1). f_equal. lia. }
      { unfold Inv. split; [|exact Hm0].
        rewrite (firstn_S_nth 0 j A HAj), (firstn_S_nth 0 j B HBj), HxA, HxB.
        rewrite cmpl_snoc by (rewrite !length_firstn; lia).
        rewrite bits.unsigned_or, bits.unsigned_xor, !wob_unsigned, Hcv.
        rewrite Z.lor_comm. reflexivity. }
    }
    assert (Hbl : map.get l0' "n" = Some (bits.of_Z 32 (Z.of_nat N))).
    { cbv [l0']. rewrite <- Hn. rewrite Zmod.of_Z_unsigned. getl. }
    assert (Hinv0 : Inv 0%nat c mem) by (unfold Inv; cbn [firstn cmpl]; split; [reflexivity | exact Hm]).
    pose proof (while_counter_c functions body l0' "n" N Inv HN Hbl ltac:(discriminate) ltac:(discriminate) Hstep tr mem 0%nat c ltac:(lia) Hinv0) as W.
    eapply WeakestPreconditionProperties.Proper_cmd; [ | exact W ].
    intros tr1 m1 l1 (-> & cv & -> & (Hcv & Hm1)).
    eexists. split; [unfold lc; cbn; rewrite map.get_put_diff by discriminate; rewrite map.get_put_same; reflexivity|].
    split; [reflexivity|]. split; [exact Hm1|].
    eexists. split; [reflexivity|].
    rewrite Hcv. rewrite (firstn_all2 A) by lia. rewrite (firstn_all2 B) by lia. reflexivity.
  Qed.
End Proofs.

Print Assumptions ctcmp_ok.
