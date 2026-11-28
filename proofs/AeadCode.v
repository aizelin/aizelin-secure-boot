(** Jalon 1 (AEAD) : chiffrement par flux et composition ChaCha20-Poly1305 en bedrock2 (suite de [Poly1305Code.v]). *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import bedrock2.Syntax bedrock2.NotationsCustomEntry bedrock2.ProgramLogic.
Require Import bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.Map.SeparationLogic bedrock2.Array.
Require Import bedrock2.Scalars bedrock2.Loops bedrock2.ZnWords.
Require Import Rupicola.Lib.Api bedrock2.WeakestPreconditionProperties.
Require Import Crypto.Bedrock.Specs.Field.
From AizelinSBProofs Require Import Field1305Gen Poly1305Field ArrByte PolyLoop Poly1305Lists Poly1305Code.
From AizelinSB Require Import ChaCha20 Poly1305.
Import ListNotations.
Import Syntax Syntax.Coercions NotationsCustomEntry ProgramLogic.Coercions.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep1305.
Local Existing Instance frep1305_ok.

Lemma xor_snoc P Q x y : length P = length Q -> ChaCha20.xor_bytes (P ++ [x]) (Q ++ [y]) = ChaCha20.xor_bytes P Q ++ [Z.lxor x y].
Proof.
  revert Q. induction P as [|u P IH]; intros [|v Q] H; cbn in H; try lia.
  - reflexivity.
  - cbn [app ChaCha20.xor_bytes]. rewrite IH by lia. reflexivity.
Qed.

Lemma length_xor_bytes P Q : length P = length Q -> length (ChaCha20.xor_bytes P Q) = length P.
Proof.
  revert Q. induction P as [|u P IH]; intros [|v Q] H; cbn in H; try lia; cbn; [reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.

Lemma xor_firstn P Q : (length P <= length Q)%nat -> ChaCha20.xor_bytes P (firstn (length P) Q) = ChaCha20.xor_bytes P Q.
Proof.
  revert Q. induction P as [|u P IH]; intros Q H.
  - cbn. destruct Q; reflexivity.
  - destruct Q as [|v Q]; cbn in H; [lia|]. cbn. rewrite IH by lia. reflexivity.
Qed.

(** [dst[i] := a[i] ^ b[i]] pour [i < n]. *)
Definition xor_fn : string * func :=
  ("p1305_xor", (["dst"; "a"; "b"; "n"], [], bedrock_func_body:(
    t = $0;
    while (t < n) {
      store1(dst + t, load1(a + t) ^ load1(b + t));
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

  Theorem xor_ok (functions : Interface.map.rep) :
    Interface.map.get functions "p1305_xor" = Some (snd xor_fn) ->
    forall (dst a b n : bits 32) (old ablk bblk : list Init.Byte.byte) R tr mem,
      (arr dst old * (arr a ablk * (arr b bblk * R)))%sep mem ->
      Zmod.unsigned n = Z.of_nat (length ablk) -> (length ablk <= length bblk)%nat -> (length ablk <= length old)%nat ->
      Z.of_nat (length old) < 1000000 ->
      WeakestPrecondition.call functions "p1305_xor" tr mem [dst; a; b; n]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          (arr dst (List.map byte.of_Z (ChaCha20.xor_bytes (List.map byte.unsigned ablk) (List.map byte.unsigned bblk)) ++ skipn (length ablk) old)
           * (arr a ablk * (arr b bblk * R)))%sep mem').
  Proof.
    intros Hf dst a b n old ablk bblk R tr mem Hm Hn Hab Hao Hold.
    unfold Semantics.call. do 3 eexists. split; [exact Hf|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    repeat straightline.
    set (N := length ablk) in *.
    set (A := List.map byte.unsigned ablk). set (B := List.map byte.unsigned bblk).
    assert (HN : Z.of_nat N < 2 ^ 32) by (pose proof (Zmod.unsigned_range n); change (2^32) with 4294967296 in *; lia).
    set (l0 := #{ "dst" => dst; "a" => a; "b" => b; "n" => n }#).
    match goal with |- WeakestPrecondition.cmd _ (cmd.while _ ?c) _ _ _ _ => set (body := c) end.
    set (Inv := fun (j : nat) (m : map.rep) =>
      (arr dst (List.map byte.of_Z (ChaCha20.xor_bytes (firstn j A) (firstn j B)) ++ skipn j old) * (arr a ablk * (arr b bblk * R)))%sep m).
    assert (Hstep : forall j m tr0, (j < N)%nat -> Inv j m ->
      WeakestPrecondition.cmd functions body tr0 m (map.put l0 "t" (bits.of_Z 32 (Z.of_nat j)))
        (fun tr' m' l' => tr' = tr0 /\ l' = map.put l0 "t" (bits.of_Z 32 (Z.of_nat (S j))) /\ Inv (S j) m')).
    {
      intros j m0 tr0 Hj Hi. unfold Inv in Hi. subst body. repeat straightline.
      assert (HlA : length (firstn j A) = j) by (subst A; rewrite length_firstn, length_map; lia).
      assert (HlB : length (firstn j B) = j) by (subst B; rewrite length_firstn, length_map; lia).
      assert (HlO : length (List.map byte.of_Z (ChaCha20.xor_bytes (firstn j A) (firstn j B)) ++ skipn j old) = length old).
      { rewrite length_app, length_map, length_xor_bytes by lia. rewrite length_skipn. lia. }
      eexists. split.
      { cbv [WeakestPrecondition.dexpr WeakestPrecondition.expr WeakestPrecondition.expr_body WeakestPrecondition.load WeakestPrecondition.get WeakestPrecondition.literal dlet.dlet].
        cbv [l0]. evx2. reflexivity. }
      eapply arr_store; [ ecancel_assumption | | ].
      { rewrite HlO. subst a0. rewrite Zmod.unsigned_of_Z_small by (split; [lia | change (2^32) with 4294967296; lia]). lia. }
      intros m1 Hmo.
      repeat straightline.
      assert (Hidx : Z.to_nat (Zmod.unsigned (Zmod.of_Z (2^32) (Z.of_nat j))) = j).
      { rewrite Zmod.unsigned_of_Z_small by (split; [lia | change (2^32) with 4294967296; lia]). apply Nat2Z.id. }
      rewrite Hidx in Hmo.
      assert (Hv : Zmod.unsigned (Zmod.xor (word_of_byte (nth j ablk Byte.x00)) (word_of_byte (nth j bblk Byte.x00)) : bits 32)
                   = Z.lxor (byte.unsigned (nth j ablk Byte.x00)) (byte.unsigned (nth j bblk Byte.x00))).
      { rewrite bits.unsigned_xor, !wob_unsigned. reflexivity. }
      rewrite Hv in Hmo.
      rewrite (setnth_out (ChaCha20.xor_bytes (firstn j A) (firstn j B)) _ old j) in Hmo by (try rewrite length_xor_bytes; lia).
      assert (HAj : (j < length A)%nat) by (subst A; rewrite length_map; lia).
      assert (HBj : (j < length B)%nat) by (subst B; rewrite length_map; lia).
      assert (HxA : nth j A 0 = byte.unsigned (nth j ablk Byte.x00)) by (subst A; rewrite (nth_indep _ 0 (byte.unsigned Byte.x00)) by (rewrite length_map; lia); rewrite map_nth; reflexivity).
      assert (HxB : nth j B 0 = byte.unsigned (nth j bblk Byte.x00)) by (subst B; rewrite (nth_indep _ 0 (byte.unsigned Byte.x00)) by (rewrite length_map; lia); rewrite map_nth; reflexivity).
      split.
      { subst l t. rewrite map.put_put_same. f_equal. rewrite <- (Zmod.of_Z_add (Z.of_nat j) 1). f_equal. lia. }
      { unfold Inv. rewrite (firstn_S_nth 0 j A HAj), (firstn_S_nth 0 j B HBj), HxA, HxB.
        rewrite xor_snoc by lia. exact Hmo. }
    }
    assert (Hbl : map.get l0 "n" = Some (bits.of_Z 32 (Z.of_nat N))).
    { cbv [l0]. rewrite <- Hn. rewrite Zmod.of_Z_unsigned. getl. }
    assert (Hinv0 : Inv 0%nat mem) by (unfold Inv; cbn [firstn app List.map ChaCha20.xor_bytes skipn]; exact Hm).
    pose proof (while_counter_var functions body l0 "n" N Inv HN Hbl ltac:(discriminate) Hstep tr mem 0%nat ltac:(lia) Hinv0) as W.
    eapply WeakestPreconditionProperties.Proper_cmd; [ | exact W ].
    intros tr1 m1 l1 (-> & -> & Hinv).
    eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    unfold Inv in Hinv.
    assert (E1 : firstn N A = A) by (subst A; apply firstn_all2; rewrite length_map; lia).
    assert (E2 : ChaCha20.xor_bytes A (firstn N B) = ChaCha20.xor_bytes A B).
    { assert (HlA : length A = N) by (subst A; rewrite length_map; lia).
      rewrite <- HlA at 1. rewrite <- (xor_firstn A B) by (subst A B; rewrite !length_map; lia). rewrite HlA. reflexivity. }
    rewrite E1, E2 in Hinv. exact Hinv.
Qed.
End Proofs.
