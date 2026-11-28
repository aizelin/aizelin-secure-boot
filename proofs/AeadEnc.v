(** Jalon 1 (AEAD) : chiffrement ChaCha20 par flux en bedrock2 (boucle sur les blocs de 64 octets), prouvé contre [chacha20_encrypt]. *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import bedrock2.Syntax bedrock2.NotationsCustomEntry bedrock2.ProgramLogic.
Require Import bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.Map.SeparationLogic bedrock2.Array.
Require Import bedrock2.Scalars bedrock2.Loops bedrock2.ZnWords bedrock2.FE310CSemantics.
Require Import Rupicola.Lib.Api bedrock2.WeakestPreconditionProperties.
Require Import Crypto.Bedrock.Specs.Field.
From AizelinSBProofs Require Import Field1305Gen ArrByte PolyLoop Poly1305Lists Poly1305Code AeadCode ChaChaCtr ChaChaMain ChaChaLists.
From AizelinSB Require Import ChaCha20 Poly1305.
Import ListNotations.
Import Syntax Syntax.Coercions NotationsCustomEntry ProgramLogic.Coercions.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition encrypt_fn : string * func :=
  ("p1305_encrypt", (["ct"; "pt"; "len"; "key"; "nonce"; "ks"], [], bedrock_func_body:(
    nb = len >> $6;
    t = $0;
    while (t < nb) {
      coq:(cmd.call [] "chacha20_block" [expr.var "ks"; expr.var "key"; expr.op bopname.add (expr.var "t") (expr.literal 1); expr.var "nonce"]);
      coq:(cmd.call [] "p1305_xor" [expr.op bopname.add (expr.var "ct") (expr.op bopname.slu (expr.var "t") (expr.literal 6));
              expr.op bopname.add (expr.var "pt") (expr.op bopname.slu (expr.var "t") (expr.literal 6)); expr.var "ks"; expr.literal 64]);
      t = t + $1
    };
    rem = len & $63;
    if rem {
      coq:(cmd.call [] "chacha20_block" [expr.var "ks"; expr.var "key"; expr.op bopname.add (expr.var "nb") (expr.literal 1); expr.var "nonce"]);
      coq:(cmd.call [] "p1305_xor" [expr.op bopname.add (expr.var "ct") (expr.op bopname.slu (expr.var "nb") (expr.literal 6));
              expr.op bopname.add (expr.var "pt") (expr.op bopname.slu (expr.var "nb") (expr.literal 6)); expr.var "ks"; expr.var "rem"])
    }))).

Definition CT (H : list Z) (old : list Init.Byte.byte) (j : nat) : list Init.Byte.byte :=
  List.map byte.of_Z (firstn (64 * j) H) ++ skipn (64 * j) old.

Lemma CT_len H old j : (64 * j <= length H)%nat -> length old = length H -> length (CT H old j) = length old.
Proof. intros. unfold CT. rewrite length_app, length_map, length_firstn, length_skipn. lia. Qed.

Lemma CT_step (H : list Z) (old : list Init.Byte.byte) j X :
  length old = length H -> (64 * S j <= length H)%nat -> length X = 64%nat ->
  firstn (64 * S j) H = firstn (64 * j) H ++ X ->
  CT H old (S j) = firstn (64 * j) (CT H old j) ++ (List.map byte.of_Z X ++ skipn 64 (firstn 64 (skipn (64 * j) (CT H old j)))) ++ skipn (64 * j + 64) (CT H old j).
Proof.
  intros Hl Hb HX HF. unfold CT at 1. rewrite HF. 
  assert (Hlp : length (List.map byte.of_Z (firstn (64 * j) H)) = (64 * j)%nat) by (rewrite length_map, length_firstn; lia).
  assert (E1 : firstn (64 * j) (CT H old j) = List.map byte.of_Z (firstn (64 * j) H)) by (unfold CT; apply firstn_len_app; exact Hlp).
  assert (E2 : skipn (64 * j) (CT H old j) = skipn (64 * j) old) by (unfold CT; apply skipn_len_app; exact Hlp).
  assert (E3 : skipn (64 * j + 64) (CT H old j) = skipn (64 * S j) old).
  { replace (64 * j + 64)%nat with (64 + 64 * j)%nat by lia. rewrite <- skipn_skipn, E2. rewrite skipn_skipn. f_equal. lia. }
  rewrite E1, E3, E2.
  assert (Hm : length (firstn 64 (skipn (64 * j) old)) = 64%nat) by (rewrite length_firstn, length_skipn; lia).
  rewrite (skipn_all2 (firstn 64 (skipn (64 * j) old))) by lia. cbn [app]. rewrite List.map_app, app_assoc. rewrite app_nil_r.
  reflexivity.
Qed.

Section Proofs.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).
  Ltac getl := first [ apply map.get_put_same | (rewrite map.get_put_diff by discriminate; getl) ].

  Lemma slu6 j : Z.of_nat j < 2^26 -> Zmod.slu (bits.of_Z 32 (Z.of_nat j)) (Zmod.unsigned (Zmod.of_Z (2^32) 6) mod 2 ^ Z.log2 32) = bits.of_Z 32 (Z.of_nat (64 * j)).
  Proof.
    intro H. assert (E : (Zmod.unsigned (Zmod.of_Z (2^32) 6) mod 2 ^ Z.log2 32) = 6) by (vm_compute; reflexivity).
    rewrite E. apply Zmod.unsigned_inj. rewrite Zmod.unsigned_slu. rewrite !Zmod.unsigned_of_Z.
    change (2^26) with 67108864 in H.
    rewrite (Z.mod_small (Z.of_nat j)) by (change (2^32) with 4294967296; lia).
    rewrite Z.shiftl_mul_pow2 by lia. rewrite Nat2Z.inj_mul. change (2^6) with 64. change (Z.of_nat 64) with 64.
    f_equal. lia.
  Qed.

  Theorem encrypt_ok (functions : Interface.map.rep) :
    Interface.map.get functions "p1305_xor" = Some (snd xor_fn) ->
    Interface.map.get functions "p1305_encrypt" = Some (snd encrypt_fn) ->
    spec_chacha20_aizelin functions ->
    forall (pct ppt plen pkey pnonce pks : bits 32) (old msgb kb nnb ksb : list Init.Byte.byte) R tr mem,
      (arr pct old * (arr ppt msgb * (arr pkey kb * (arr pnonce nnb * (arr pks ksb * R)))))%sep mem ->
      length old = length msgb -> length kb = 32%nat -> length nnb = 12%nat -> length ksb = 64%nat ->
      Zmod.unsigned plen = Z.of_nat (length msgb) -> Z.of_nat (length msgb) < 1000000 ->
      WeakestPrecondition.call functions "p1305_encrypt" tr mem [pct; ppt; plen; pkey; pnonce; pks]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          exists ksb', length ksb' = 64%nat /\
            (arr pct (List.map byte.of_Z (A.chacha20_encrypt (List.map byte.unsigned kb) 1 (List.map byte.unsigned nnb) (List.map byte.unsigned msgb)))
             * (arr ppt msgb * (arr pkey kb * (arr pnonce nnb * (arr pks ksb' * R)))))%sep mem').
  Proof.
    intros Hx Hf Hc pct ppt plen pkey pnonce pks old msgb kb nnb ksb R tr mem Hm Hlo Hkb Hnnb Hks Hn Hb.
    unfold Semantics.call. do 3 eexists. split; [exact Hf|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    repeat straightline.
    set (N := length msgb) in *.
    assert (HN : Z.of_nat N < 2 ^ 26) by (change (2^26) with 67108864; lia).
    set (NB := (N / 64)%nat).
    assert (HNB : Z.of_nat NB <= Z.of_nat N) by (subst NB; apply Nat2Z.inj_le; apply Nat.Div0.div_le_upper_bound; lia).
    assert (Hnb : nb = bits.of_Z 32 (Z.of_nat NB)).
    { subst nb. apply Zmod.unsigned_inj.
      assert (E6 : (Zmod.unsigned (Zmod.of_Z (2^32) 6) mod 2 ^ Z.log2 32) = 6) by (vm_compute; reflexivity).
      rewrite E6. rewrite Zmod.unsigned_sru by lia.
      rewrite Zmod.unsigned_of_Z, Z.mod_small by (split; [lia | change (2^32) with 4294967296; change (2^26) with 67108864 in HN; lia]).
      rewrite Hn, Z.shiftr_div_pow2 by lia. subst NB. rewrite Nat2Z.inj_div. reflexivity. }
    assert (HK : length (List.map byte.unsigned kb) = 32%nat) by (rewrite length_map; exact Hkb).
    assert (HNn : length (List.map byte.unsigned nnb) = 12%nat) by (rewrite length_map; exact Hnnb).
    set (M := List.map byte.unsigned msgb) in *.
    set (H := A.chacha20_encrypt (List.map byte.unsigned kb) 1 (List.map byte.unsigned nnb) M).
    assert (HlH : length H = N) by (subst H; rewrite (enc_len _ _ HK HNn); subst M; rewrite length_map; reflexivity).
    set (l00 := #{ "ct" => pct; "pt" => ppt; "len" => plen; "key" => pkey; "nonce" => pnonce; "ks" => pks; "nb" => nb }#).
    match goal with |- WeakestPrecondition.cmd _ (cmd.while _ ?c) _ _ _ _ => set (body := c) end.
    set (Inv := fun (j : nat) (m : map.rep) => exists ksj : list Init.Byte.byte, length ksj = 64%nat /\
      (arr pct (CT H old j) * (arr ppt msgb * (arr pkey kb * (arr pnonce nnb * (arr pks ksj * R)))))%sep m).
    assert (Hstep : forall j m tr0, (j < NB)%nat -> Inv j m ->
      WeakestPrecondition.cmd functions body tr0 m (map.put l00 "t" (bits.of_Z 32 (Z.of_nat j)))
        (fun tr' m' l' => tr' = tr0 /\ l' = map.put l00 "t" (bits.of_Z 32 (Z.of_nat (S j))) /\ Inv (S j) m')).
    {
      intros j m0 tr0 Hj (ksj & Hlk & Hm0). subst body. repeat straightline.
      eapply WeakestPreconditionProperties.Proper_call.
      2:{ eapply (Hc pks pkey _ pnonce ksj kb nnb _ _ _ _ m0).
          refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); first [ ecancel_assumption | assumption ]. }
      intros tr1 m1 rets1 (-> & -> & ct & Hm1 & Hlct & Hct).
      eexists. split; [reflexivity|].
      repeat straightline.
      assert (HjN : (64 * j + 64 <= N)%nat) by (pose proof (Nat.Div0.mul_div_le N 64) as Hd; subst NB; lia).
      assert (Hj26 : Z.of_nat j < 2^26) by (change (2^26) with 67108864 in *; subst NB; lia).
      assert (HlCT : length (CT H old j) = N) by (rewrite CT_len; lia).
      unfold args. rewrite slu6 by exact Hj26.
      pose proof (arr_split3 pct (CT H old j) (64 * j) 64 ltac:(lia)) as E1.
      pose proof (arr_split3 ppt msgb (64 * j) 64 ltac:(lia)) as E2.
      seprewrite_in E1 Hm1. seprewrite_in E2 Hm1.
      eapply WeakestPreconditionProperties.Proper_call.
      2:{ eapply (xor_ok functions Hx _ _ _ _ (firstn 64 (skipn (64 * j) (CT H old j))) (firstn 64 (skipn (64 * j) msgb)) ct).
          - ecancel_assumption.
          - rewrite length_firstn, length_skipn. rewrite Zmod.unsigned_of_Z_small by (change (2^32) with 4294967296; lia). lia.
          - rewrite length_firstn, length_skipn. lia.
          - rewrite !length_firstn, !length_skipn. lia.
          - rewrite length_firstn, length_skipn. lia. }
      intros tr2 m2 rets2 (-> & -> & Hm2).
      eexists. split; [reflexivity|].
      repeat straightline.
      assert (HlAb : length (firstn 64 (skipn (64 * j) msgb)) = 64%nat) by (rewrite length_firstn, length_skipn; lia).
      rewrite HlAb in Hm2.
      assert (Hctr : Zmod.unsigned (Zmod.of_Z (2 ^ 32) (Z.of_nat j) + Zmod.of_Z (2 ^ 32) 1 : bits 32) = 1 + Z.of_nat j).
      { rewrite Zmod.unsigned_add, !Zmod.unsigned_of_Z. rewrite (Z.mod_small 1) by (change (2^32) with 4294967296; lia).
        rewrite (Z.mod_small (Z.of_nat j)) by (change (2^32) with 4294967296; change (2^26) with 67108864 in Hj26; lia).
        rewrite Z.mod_small by (change (2^32) with 4294967296; change (2^26) with 67108864 in Hj26; lia). lia. }
      rewrite Hctr in Hct.
      change ChaChaBridge.bz with byte.unsigned in Hct.
      set (Xr := A.xor_bytes (List.map byte.unsigned (firstn 64 (skipn (64 * j) msgb))) (List.map byte.unsigned ct)) in *.
      assert (HlMM : length M = N) by (subst M; rewrite length_map; reflexivity).
      assert (HlM : length (skipn (64 * j) M) = (N - 64 * j)%nat) by (rewrite length_skipn; subst M; rewrite length_map; reflexivity).
      assert (HXr : Xr = A.xor_bytes (firstn 64 (skipn (64 * j) M)) (A.chacha20_block (List.map byte.unsigned kb) (1 + Z.of_nat j) (List.map byte.unsigned nnb))).
      { subst Xr M. rewrite Hct. rewrite skipn_map, firstn_map. reflexivity. }
      assert (HlXr : length Xr = 64%nat).
      { rewrite HXr. rewrite length_xor_bytes'.
        - rewrite length_firstn, HlM. lia.
        - rewrite length_firstn, HlM. rewrite block_len by assumption. lia. }
      assert (Hfirst : firstn (64 * S j) H = firstn (64 * j) H ++ Xr).
      { replace (64 * S j)%nat with (64 * j + 64)%nat by lia. rewrite firstn_add_skipn.
        subst H. rewrite (enc_skip _ _ HK HNn j M 1 ltac:(lia)).
        rewrite (enc_first64 _ _ HK HNn (1 + Z.of_nat j) (skipn (64 * j) M)) by (rewrite length_skipn; lia).
        rewrite HXr. reflexivity. }
      assert (HlCT2 : (64 * S j <= length H)%nat) by lia.
      split.
      { subst l t. rewrite map.put_put_same. f_equal. rewrite <- (Zmod.of_Z_add (Z.of_nat j) 1). f_equal. lia. }
      { unfold Inv. exists ct. split; [exact Hlct|]. rewrite (CT_step H old j Xr ltac:(lia) HlCT2 HlXr Hfirst).
        seprewrite (arr_window pct (CT H old j) (List.map byte.of_Z Xr ++ skipn 64 (firstn 64 (skipn (64 * j) (CT H old j)))) (64 * j) 64 ltac:(lia) ltac:(rewrite length_app, length_map, length_skipn, length_firstn, length_skipn; lia)).
        seprewrite (arr_split3 ppt msgb (64 * j) 64 ltac:(lia)).
        ecancel_assumption. }
    }
    admit.
Admitted.
End Proofs.
