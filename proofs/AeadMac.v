(** Jalon 1 (AEAD) : Poly1305 sur [aad ++ pad ++ ct ++ pad ++ longueurs] en bedrock2. *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import bedrock2.Syntax bedrock2.NotationsCustomEntry bedrock2.ProgramLogic.
Require Import bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.Map.SeparationLogic bedrock2.Array.
Require Import bedrock2.Scalars bedrock2.Loops bedrock2.ZnWords.
Require Import Rupicola.Lib.Api bedrock2.WeakestPreconditionProperties.
Require Import Crypto.Bedrock.Specs.Field.
From AizelinSBProofs Require Import Field1305Gen Poly1305Field ArrByte PolyLoop Poly1305Lists Poly1305Code AeadCode AeadLists.
From AizelinSB Require Import ChaCha20 Poly1305.
Import ListNotations.
Import Syntax Syntax.Coercions NotationsCustomEntry ProgramLogic.Coercions.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep1305.
Local Existing Instance frep1305_ok.

Definition updpad_fn : string * func :=
  ("p1305_updpad", (["acc"; "r"; "ts"; "tmp"; "msg"; "len"; "pad"; "zb"], [], bedrock_func_body:(
    full = (len >> $4) << $4;
    coq:(cmd.call [] "p1305_blocks" [expr.var "acc"; expr.var "r"; expr.var "ts"; expr.var "tmp"; expr.var "msg"; expr.var "full"]);
    rem = len & $15;
    if rem {
      coq:(cmd.call [] "p1305_zero17" [expr.var "pad"]);
      coq:(cmd.call [] "p1305_zero17" [expr.var "zb"]);
      coq:(cmd.call [] "p1305_xor" [expr.var "pad"; expr.op bopname.add (expr.var "msg") (expr.var "full"); expr.var "zb"; expr.var "rem"]);
      coq:(cmd.call [] "p1305_step" [expr.var "acc"; expr.var "r"; expr.var "ts"; expr.var "tmp"; expr.var "pad"; expr.literal 16])
    }))).

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).
  Ltac getl := first [ apply map.get_put_same | (rewrite map.get_put_diff by discriminate; getl) ].
  Local Notation felem := Specs.Field.felem.

  Definition StepSpec (functions : Interface.map.rep) : Prop :=
    forall (pacc pr pt ptmp pmsg n : bits 32) (a r : felem) (tv told blk : list Init.Byte.byte) R tr mem,
      (FElem pacc a * (FElem pr r * (arr pt tv * (arr ptmp told * (arr pmsg blk * R)))))%sep mem ->
      bounded_by tight_bounds a -> bounded_by tight_bounds r ->
      length tv = 20%nat -> length told = 17%nat ->
      Zmod.unsigned n = Z.of_nat (length blk) -> (length blk <= 16)%nat ->
      WeakestPrecondition.call functions "p1305_step" tr mem [pacc; pr; pt; ptmp; pmsg; n]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          exists a' : felem, bounded_by tight_bounds a' /\
            Zmod.unsigned (feval a') = ((Zmod.unsigned (feval a) + block_value (List.map byte.unsigned blk)) * Zmod.unsigned (feval r)) mod p1305 /\
            exists tv', length tv' = 20%nat /\
              (FElem pacc a' * (FElem pr r * (arr pt tv' * (arr ptmp (pad_block blk) * (arr pmsg blk * R)))))%sep mem').

  Definition BlocksSpec (functions : Interface.map.rep) : Prop :=
    forall (pacc pr pt ptmp pmsg plen : bits 32) (a r : felem) (tv told msgb : list Init.Byte.byte) R tr mem,
      (FElem pacc a * (FElem pr r * (arr pt tv * (arr ptmp told * (arr pmsg msgb * R)))))%sep mem ->
      bounded_by tight_bounds a -> bounded_by tight_bounds r ->
      length tv = 20%nat -> length told = 17%nat ->
      Zmod.unsigned plen = Z.of_nat (length msgb) -> Z.of_nat (length msgb) < 1000000 ->
      WeakestPrecondition.call functions "p1305_blocks" tr mem [pacc; pr; pt; ptmp; pmsg; plen]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          exists a' : felem, bounded_by tight_bounds a' /\
            Zmod.unsigned (feval a') = fold_left (acc_step (Zmod.unsigned (feval r))) (A.chunk 16 (List.map byte.unsigned msgb)) (Zmod.unsigned (feval a)) /\
            exists tv' told', length tv' = 20%nat /\ length told' = 17%nat /\
              (FElem pacc a' * (FElem pr r * (arr pt tv' * (arr ptmp told' * (arr pmsg msgb * R)))))%sep mem').

  Theorem updpad_ok (functions : Interface.map.rep) :
    Interface.map.get functions "p1305_zero17" = Some (snd zero17) ->
    Interface.map.get functions "p1305_updpad" = Some (snd updpad_fn) ->
    Interface.map.get functions "p1305_xor" = Some (snd xor_fn) ->
    StepSpec functions -> BlocksSpec functions ->
    forall (pacc pr pts ptmp pmsg plen ppad pzb : bits 32) (a r : felem) (tsb tb padb zbb msgb : list Init.Byte.byte) R tr mem,
      (FElem pacc a * (FElem pr r * (arr pts tsb * (arr ptmp tb * (arr ppad padb * (arr pzb zbb * (arr pmsg msgb * R)))))))%sep mem ->
      bounded_by tight_bounds a -> bounded_by tight_bounds r ->
      length tsb = 20%nat -> length tb = 17%nat -> length padb = 17%nat -> length zbb = 17%nat ->
      Zmod.unsigned plen = Z.of_nat (length msgb) -> Z.of_nat (length msgb) < 1000000 ->
      WeakestPrecondition.call functions "p1305_updpad" tr mem [pacc; pr; pts; ptmp; pmsg; plen; ppad; pzb]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          exists a' : felem, bounded_by tight_bounds a' /\
            Zmod.unsigned (feval a') = fold_left (acc_step (Zmod.unsigned (feval r)))
               (A.chunk 16 (List.map byte.unsigned msgb ++ P.pad16 (List.map byte.unsigned msgb))) (Zmod.unsigned (feval a)) /\
            exists tsb' tb' padb' zbb', length tsb' = 20%nat /\ length tb' = 17%nat /\ length padb' = 17%nat /\ length zbb' = 17%nat /\
              (FElem pacc a' * (FElem pr r * (arr pts tsb' * (arr ptmp tb' * (arr ppad padb' * (arr pzb zbb' * (arr pmsg msgb * R)))))))%sep mem').
  Proof.
    intros Hz Hu Hx Hstep Hblocks pacc pr pts ptmp pmsg plen ppad pzb a r tsb tb padb zbb msgb R tr mem Hm Ha Hr Hts Htb Hpad Hzb Hn Hb.
    unfold Semantics.call. do 3 eexists. split; [exact Hu|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    repeat straightline.
    set (N := length msgb) in *.
    set (F := (N - N mod 16)%nat).
    assert (HF : (F <= N)%nat) by (subst F; lia).
    assert (Hfull : full = bits.of_Z 32 (Z.of_nat F)).
    { subst full. apply Zmod.unsigned_inj.
      assert (E4 : (Zmod.unsigned (Zmod.of_Z (2^32) 4) mod 2 ^ Z.log2 32) = 4) by (vm_compute; reflexivity).
      rewrite E4. rewrite Zmod.unsigned_slu, Zmod.unsigned_sru by lia.
      rewrite Hn, Z.shiftr_div_pow2 by lia. rewrite Z.shiftl_mul_pow2 by lia.
      rewrite Zmod.unsigned_of_Z. change (2^4) with 16.
      assert (HFZ : Z.of_nat F = (Z.of_nat N / 16) * 16).
      { subst F. pose proof (Nat.div_mod_eq N 16). rewrite Nat2Z.inj_sub by (pose proof (Nat.mod_le N 16 ltac:(lia)); lia).
        rewrite Nat2Z.inj_mod. change (Z.of_nat 16) with 16. pose proof (Z.div_mod (Z.of_nat N) 16 ltac:(lia)). lia. }
      rewrite HFZ. reflexivity. }
    assert (HFlt : Z.of_nat F < 2 ^ 32) by (change (2^32) with 4294967296; lia).
    pose proof Hm as Hm0. seprewrite_in (arr_split2 pmsg msgb F HF) Hm0.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (Hblocks pacc pr pts ptmp pmsg _ a r tsb tb (firstn F msgb) _ _ _); try assumption.
        { ecancel_assumption. }
        { rewrite Hfull, length_firstn. rewrite Zmod.unsigned_of_Z_small by lia. f_equal. lia. }
        { rewrite length_firstn. lia. } }
    intros tr1 mem1 rets1 (-> & -> & a1 & Ha1 & Hv1 & tv1 & told1 & Htv1 & Htold1 & Hm1).
    eexists. split; [reflexivity|].
    repeat straightline.
    assert (Hrem : Zmod.unsigned rem = Z.of_nat (N mod 16)).
    { subst rem. rewrite Zmod.unsigned_and_small by (vm_compute; discriminate).
      rewrite Hn. replace (Zmod.unsigned (15 : bits 32)) with (Z.ones 4) by (vm_compute; reflexivity).
      rewrite Z.land_ones by lia. change (2 ^ 4) with (Z.of_nat 16). symmetry. exact (Nat2Z.inj_mod N 16). }
    assert (HNmod : (N mod 16 < 16)%nat) by (apply Nat.mod_upper_bound; lia).
    assert (HFN : N = (F + N mod 16)%nat) by (subst F; pose proof (Nat.mod_le N 16 ltac:(lia)); lia).
    set (L := List.map byte.unsigned msgb).
    assert (HlL : length L = N) by (subst L; rewrite length_map; reflexivity).
    eexists. split.
    { cbv [WeakestPrecondition.dexpr WeakestPrecondition.expr WeakestPrecondition.expr_body WeakestPrecondition.get dlet.dlet].
      eexists. split; [getl|]. reflexivity. }
    split; intros Hrz.
    - assert (Hrpos : (0 < N mod 16)%nat) by (rewrite Hrem in Hrz; lia).
      set (rr := (N mod 16)%nat) in *.
      assert (Hlsk : length (skipn F msgb) = rr) by (rewrite length_skipn; lia).
      repeat straightline.
      eapply WeakestPreconditionProperties.Proper_call.
      2:{ eapply (zero17_ok functions Hz ppad padb _ _ _); [ecancel_assumption | exact Hpad]. }
      intros tr2 m2 rets2 (-> & -> & Hm2).
      eexists. split; [reflexivity|].
      repeat straightline.
      eapply WeakestPreconditionProperties.Proper_call.
      2:{ eapply (zero17_ok functions Hz pzb zbb _ _ _); [ecancel_assumption | exact Hzb]. }
      intros tr3 m3 rets3 (-> & -> & Hm3).
      eexists. split; [reflexivity|].
      repeat straightline.
      unfold args. rewrite Hfull.
      eapply WeakestPreconditionProperties.Proper_call.
      2:{ eapply (xor_ok functions Hx ppad (Zmod.add pmsg (bits.of_Z 32 (Z.of_nat F))) pzb rem (repeat Byte.x00 17) (skipn F msgb) (repeat Byte.x00 17) _ _ _).
          - ecancel_assumption.
          - rewrite Hrem, Hlsk. reflexivity.
          - rewrite Hlsk, repeat_length. lia.
          - rewrite Hlsk, repeat_length. lia.
          - rewrite repeat_length. lia. }
      intros tr4 m4 rets4 (-> & -> & Hm4).
      eexists. split; [reflexivity|].
      repeat straightline.
      set (T := skipn F msgb) in *.
      assert (HlT : length T = rr) by exact Hlsk.
      assert (HP : List.map byte.of_Z (A.xor_bytes (List.map byte.unsigned T) (List.map byte.unsigned (repeat Byte.x00 17))) ++ skipn (length T) (repeat Byte.x00 17)
                   = T ++ repeat Byte.x00 (17 - rr)).
      { assert (E0 : List.map byte.unsigned (repeat Byte.x00 17) = repeat 0 17) by (vm_compute; reflexivity).
        rewrite E0, xor_zero_r by (rewrite length_map; lia).
        rewrite map_map. assert (E1 : List.map (fun x => byte.of_Z (byte.unsigned x)) T = T).
        { clear. induction T as [|t T IH]; [reflexivity|]. cbn. rewrite byte.of_Z_unsigned, IH. reflexivity. }
        rewrite E1. rewrite HlT. rewrite skipn_repeat'. reflexivity. }
      rewrite HP in Hm4.
      set (padarr := T ++ repeat Byte.x00 (17 - rr)) in *.
      assert (HlPad : length padarr = 17%nat) by (subst padarr; rewrite length_app, repeat_length; lia).
      assert (Hblk16 : firstn 16 padarr = T ++ repeat Byte.x00 (16 - rr)).
      { subst padarr. rewrite firstn_app, (firstn_all2 T) by lia.
        rewrite HlT, firstn_repeat'. rewrite Nat.min_l by lia. reflexivity. }
      assert (HlB16 : length (firstn 16 padarr) = 16%nat) by (rewrite length_firstn; lia).
      seprewrite_in (arr_split2 ppad padarr 16 ltac:(lia)) Hm4.
      eapply WeakestPreconditionProperties.Proper_call.
      2:{ eapply (Hstep pacc pr pts ptmp ppad _ a1 r tv1 told1 (firstn 16 padarr) _ _ _); try assumption.
          - ecancel_assumption.
          - rewrite HlB16. rewrite Zmod.unsigned_of_Z_small by (change (2^32) with 4294967296; lia). reflexivity.
          - lia. }
      intros tr5 m5 rets5 (-> & -> & a2 & Ha2 & Hv2 & tv2 & Htv2 & Hm5).
      eexists. split; [reflexivity|].
      exists []. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists a2. split; [exact Ha2|]. split.
      { rewrite Hv2, Hv1. rewrite fold_pad. rewrite HlL.
        assert (Hne : Nat.eqb (N mod 16) 0 = false) by (apply Nat.eqb_neq; lia).
        rewrite Hne. unfold acc_step. rewrite Hblk16.
        assert (EM : List.map byte.unsigned (T ++ repeat Byte.x00 (16 - rr)) = skipn (N - N mod 16) L ++ repeat 0 (16 - N mod 16)).
        { rewrite List.map_app. f_equal.
          - subst T L. rewrite skipn_map. reflexivity.
          - assert (E0 : forall k, List.map byte.unsigned (repeat Byte.x00 k) = repeat 0 k) by (induction k; [reflexivity | cbn; rewrite IHk; reflexivity]).
            rewrite E0. reflexivity. }
        rewrite EM. unfold P.block_value. 
        assert (Hfl : firstn (N - N mod 16) L = List.map byte.unsigned (firstn F msgb)) by (subst L F; rewrite firstn_map; reflexivity).
        rewrite Hfl. 
        assert (Hlen : length (skipn (N - N mod 16) L ++ repeat 0 (16 - N mod 16)) = 16%nat) by (rewrite length_app, length_skipn, repeat_length, HlL; lia).
        rewrite Hlen. replace (8 * Z.of_nat 16) with 128 by reflexivity.
        unfold P.block_value. reflexivity. }
      exists tv2, (pad_block (firstn 16 padarr)), padarr, (repeat Byte.x00 17).
      refine (conj Htv2 (conj _ (conj HlPad (conj (repeat_length _ _) _)))).
      { unfold pad_block. rewrite length_app, HlB16. cbn [length]. rewrite repeat_length. lia. }
      seprewrite (arr_split2 ppad padarr 16 ltac:(lia)). seprewrite (arr_split2 pmsg msgb F HF).
      ecancel_assumption.
    - assert (Hr0 : (N mod 16 = 0)%nat) by (rewrite Hrem in Hrz; exact (Nat2Z.inj (N mod 16) 0%nat Hrz)).
      repeat straightline.
      exists []. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists a1. split; [exact Ha1|]. split.
      { rewrite Hv1. rewrite fold_pad. rewrite HlL, Hr0. cbn [Nat.eqb]. 
        replace (firstn F msgb) with msgb in * by (symmetry; apply firstn_all2; lia). reflexivity. }
      exists tv1, told1, padb, zbb. refine (conj Htv1 (conj Htold1 (conj Hpad (conj Hzb _)))).
      replace (firstn F msgb) with msgb in Hm1 by (symmetry; apply firstn_all2; lia).
      rewrite (skipn_all2 msgb) in Hm1 by lia.
      cbn [array] in Hm1. ecancel_assumption.
Qed.
End Proofs.

Print Assumptions updpad_ok.
