(** Jalon 1 (AEAD) : bloc des longueurs (8 octets petit-boutistes chacune) absorbé par Poly1305. *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import bedrock2.Syntax bedrock2.NotationsCustomEntry bedrock2.ProgramLogic.
Require Import bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.Map.SeparationLogic bedrock2.Array.
Require Import bedrock2.Scalars bedrock2.Loops bedrock2.ZnWords.
Require Import Rupicola.Lib.Api bedrock2.WeakestPreconditionProperties.
Require Import Crypto.Bedrock.Specs.Field.
From AizelinSBProofs Require Import Field1305Gen Poly1305Field ArrByte PolyLoop Poly1305Lists Poly1305Code AeadCode AeadLists AeadMac.
From AizelinSB Require Import ChaCha20 Poly1305.
Import ListNotations.
Import Syntax Syntax.Coercions NotationsCustomEntry ProgramLogic.Coercions.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep1305.
Local Existing Instance frep1305_ok.

Definition lens_fn : string * func :=
  ("p1305_lens", (["acc"; "r"; "ts"; "tmp"; "lb"; "alen"; "clen"], [], bedrock_func_body:(
    coq:(cmd.call [] "p1305_zero17" [expr.var "lb"]);
    store1(lb + $0, alen & $255); store1(lb + $1, (alen >> $8) & $255);
    store1(lb + $2, (alen >> $16) & $255); store1(lb + $3, (alen >> $24) & $255);
    store1(lb + $8, clen & $255); store1(lb + $9, (clen >> $8) & $255);
    store1(lb + $10, (clen >> $16) & $255); store1(lb + $11, (clen >> $24) & $255);
    coq:(cmd.call [] "p1305_step" [expr.var "acc"; expr.var "r"; expr.var "ts"; expr.var "tmp"; expr.var "lb"; expr.literal 16])))).

Lemma wb0 (x : bits 32) : Zmod.unsigned (Zmod.and x (bits.of_Z 32 255)) = Zmod.unsigned x mod 256.
Proof.
  rewrite Zmod.unsigned_and_small by (vm_compute; discriminate).
  rewrite bits.unsigned_of_Z. rewrite (Z.mod_small 255) by (change (2^32) with 4294967296; lia).
  replace 255 with (Z.ones 8) by reflexivity. rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma wbk (x : bits 32) (k : Z) : 0 <= k < 32 ->
  Zmod.unsigned (Zmod.and (Zmod.sru x (Zmod.unsigned (Zmod.of_Z (2^32) k) mod 2 ^ Z.log2 32)) (bits.of_Z 32 255)) = (Zmod.unsigned x / 2 ^ k) mod 256.
Proof.
  intro Hk.
  assert (E : (Zmod.unsigned (Zmod.of_Z (2^32) k) mod 2 ^ Z.log2 32) = k).
  { rewrite Zmod.unsigned_of_Z_small by (change (2^32) with 4294967296; lia).
    change (Z.log2 32) with 5. change (2 ^ 5) with 32. apply Z.mod_small. lia. }
  rewrite E. rewrite Zmod.unsigned_and_small by (vm_compute; discriminate).
  rewrite bits.unsigned_of_Z. rewrite (Z.mod_small 255) by (change (2^32) with 4294967296; lia).
  rewrite Zmod.unsigned_sru by lia. rewrite Z.shiftr_div_pow2 by lia.
  replace 255 with (Z.ones 8) by reflexivity. rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma length_setnth_of' {A} (L : list A) n k x : length L = n -> (k < n)%nat -> length (setnth k x L) = n.
Proof. intros H1 H2. rewrite length_setnth by lia. exact H1. Qed.

Section Proofs.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).
  Local Notation felem := Specs.Field.felem.
  Ltac lenS := first [ assumption | apply repeat_length | (apply length_setnth_of'; [ lenS | vm_compute; lia ]) ].
  Ltac cs k H :=
    repeat straightline;
    eapply (arr_store_k _ _ _ _ _ _ _ k); [ eassumption | vm_compute; reflexivity
      | match goal with |- (k < length ?L)%nat => let E := fresh in assert (E : length L = 17%nat) by lenS; rewrite E; vm_compute; lia end
      | let m' := fresh "m" in let Hm' := fresh "Hm" in intros m' Hm' ];
    clear H; rename Hm0 into H.

  Theorem lens_ok (functions : Interface.map.rep) :
    Interface.map.get functions "p1305_zero17" = Some (snd zero17) ->
    Interface.map.get functions "p1305_lens" = Some (snd lens_fn) ->
    StepSpec functions ->
    forall (pacc pr pts ptmp plb alen clen : bits 32) (a r : felem) (tsb tb lbb : list Init.Byte.byte) R tr mem,
      (FElem pacc a * (FElem pr r * (arr pts tsb * (arr ptmp tb * (arr plb lbb * R)))))%sep mem ->
      bounded_by tight_bounds a -> bounded_by tight_bounds r ->
      length tsb = 20%nat -> length tb = 17%nat -> length lbb = 17%nat ->
      WeakestPrecondition.call functions "p1305_lens" tr mem [pacc; pr; pts; ptmp; plb; alen; clen]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          exists a' : felem, bounded_by tight_bounds a' /\
            Zmod.unsigned (feval a') = ((Zmod.unsigned (feval a) +
              P.block_value (A.Z_to_le (Zmod.unsigned alen) 8 ++ A.Z_to_le (Zmod.unsigned clen) 8)) * Zmod.unsigned (feval r)) mod p1305 /\
            exists tsb' tb' lbb', length tsb' = 20%nat /\ length tb' = 17%nat /\ length lbb' = 17%nat /\
              (FElem pacc a' * (FElem pr r * (arr pts tsb' * (arr ptmp tb' * (arr plb lbb' * R)))))%sep mem').
  Proof.
    intros Hz Hl Hstep pacc pr pts ptmp plb alen clen a r tsb tb lbb R tr mem Hm Ha Hr Hts Htb Hlb.
    unfold Semantics.call. do 3 eexists. split; [exact Hl|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (zero17_ok functions Hz plb lbb _ _ _); [ecancel_assumption | exact Hlb]. }
    intros tr1 mem1 rets1 (-> & -> & Hm1).
    eexists. split; [reflexivity|].
    cs 0%nat Hm1. cs 1%nat Hm1. cs 2%nat Hm1. cs 3%nat Hm1. cs 8%nat Hm1. cs 9%nat Hm1. cs 10%nat Hm1. cs 11%nat Hm1.
    repeat straightline.
    assert (HX : 0 <= Zmod.unsigned alen < 2 ^ 32) by (pose proof (Zmod.unsigned_range alen); change (2^32) with 4294967296 in *; lia).
    assert (HY : 0 <= Zmod.unsigned clen < 2 ^ 32) by (pose proof (Zmod.unsigned_range clen); change (2^32) with 4294967296 in *; lia).
    assert (HCH : forall CH : list Init.Byte.byte, CH = CH) by (intros; reflexivity).
    repeat match goal with H := _ : bits 32 |- _ => subst H end.
    rewrite (wbk clen 24 ltac:(lia)), (wbk clen 16 ltac:(lia)), (wbk clen 8 ltac:(lia)), wb0,
            (wbk alen 24 ltac:(lia)), (wbk alen 16 ltac:(lia)), (wbk alen 8 ltac:(lia)), wb0 in Hm1.
    cbn [setnth firstn skipn app repeat] in Hm1.
    set (X := Zmod.unsigned alen) in *. set (Y := Zmod.unsigned clen) in *.
    set (LST := [byte.of_Z (X mod 256); byte.of_Z (X / 2 ^ 8 mod 256); byte.of_Z (X / 2 ^ 16 mod 256); byte.of_Z (X / 2 ^ 24 mod 256);
                 Byte.x00; Byte.x00; Byte.x00; Byte.x00;
                 byte.of_Z (Y mod 256); byte.of_Z (Y / 2 ^ 8 mod 256); byte.of_Z (Y / 2 ^ 16 mod 256); byte.of_Z (Y / 2 ^ 24 mod 256);
                 Byte.x00; Byte.x00; Byte.x00; Byte.x00; Byte.x00]) in *.
    assert (HlL : length LST = 17%nat) by reflexivity.
    assert (HB : List.map byte.unsigned (firstn 16 LST) = A.Z_to_le X 8 ++ A.Z_to_le Y 8).
    { rewrite (le8_small X HX), (le8_small Y HY). subst LST. cbn [firstn List.map app].
      rewrite !byte.unsigned_of_Z. unfold byte.wrap. change (2 ^ 8) with 256. rewrite !Z.mod_mod by lia.
      change (byte.unsigned Byte.x00) with 0. reflexivity. }
    assert (HlB : length (firstn 16 LST) = 16%nat) by (rewrite length_firstn, HlL; reflexivity).
    seprewrite_in (arr_split2 plb LST 16 ltac:(lia)) Hm1.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (Hstep pacc pr pts ptmp plb _ a r tsb tb (firstn 16 LST) _ _ _); try assumption.
        - ecancel_assumption.
        - rewrite HlB. rewrite Zmod.unsigned_of_Z_small by (change (2^32) with 4294967296; lia). reflexivity.
        - lia. }
    intros tr2 m2 rets2 (-> & -> & a2 & Ha2 & Hv2 & tv2 & Htv2 & Hm2).
    eexists. split; [reflexivity|].
    repeat straightline.
    exists []. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    exists a2. split; [exact Ha2|]. split.
    { rewrite Hv2. unfold P.block_value. rewrite HB. rewrite List.length_app, !length_Z_to_le', Nat2Z.inj_add. reflexivity. }
    exists tv2, (pad_block (firstn 16 LST)), LST.
    refine (conj Htv2 (conj _ (conj HlL _))).
    { unfold pad_block. rewrite length_app, HlB. cbn [length]. rewrite repeat_length. lia. }
    seprewrite (arr_split2 plb LST 16 ltac:(lia)). ecancel_assumption.
Qed.
End Proofs.

Print Assumptions lens_ok.
