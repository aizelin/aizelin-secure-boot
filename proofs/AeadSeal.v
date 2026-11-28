(** Jalon 1 (AEAD) : ChaCha20-Poly1305 (RFC 8439 §2.8), chiffrement + tag, en bedrock2. *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import bedrock2.Syntax bedrock2.NotationsCustomEntry bedrock2.ProgramLogic.
Require Import bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.Map.SeparationLogic bedrock2.Array.
Require Import bedrock2.Scalars bedrock2.Loops bedrock2.ZnWords bedrock2.FE310CSemantics.
Require Import Rupicola.Lib.Api bedrock2.WeakestPreconditionProperties.
Require Import Crypto.Bedrock.Specs.Field.
From AizelinSBProofs Require Import Field1305Gen Poly1305Field ArrByte PolyLoop Poly1305Lists Poly1305Code AeadCode AeadLists AeadMac AeadLens AeadEnc ChaChaCtr ChaChaMain ChaChaLists.
From AizelinSB Require Import ChaCha20 Poly1305.
Import ListNotations.
Import Syntax Syntax.Coercions NotationsCustomEntry ProgramLogic.Coercions.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep1305.
Local Existing Instance frep1305_ok.

(** [ws] : 256 octets de travail : otk@0 (64), ks@64 (64), acc@128 (20), r@148 (20), ts@168 (20), tmp@188 (17), pad@205 (17), zb@222 (17), lb@239 (17).
    [out] : [len] octets de chiffré, puis (à [out+len]) le tag de 16 octets. *)
Definition seal_fn : string * func :=
  ("aead_seal", (["out"; "key"; "nonce"; "aad"; "alen"; "pt"; "len"; "ws"], [], bedrock_func_body:(
    coq:(cmd.call [] "chacha20_block" [expr.var "ws"; expr.var "key"; expr.literal 0; expr.var "nonce"]);
    coq:(cmd.call [] "p1305_clamp" [expr.op bopname.add (expr.var "ws") (expr.literal 188); expr.var "ws"]);
    coq:(cmd.call [] "fe1305_from_bytes" [expr.op bopname.add (expr.var "ws") (expr.literal 148); expr.op bopname.add (expr.var "ws") (expr.literal 188)]);
    coq:(cmd.call [] "p1305_zero17" [expr.op bopname.add (expr.var "ws") (expr.literal 188)]);
    coq:(cmd.call [] "fe1305_from_bytes" [expr.op bopname.add (expr.var "ws") (expr.literal 128); expr.op bopname.add (expr.var "ws") (expr.literal 188)]);
    coq:(cmd.call [] "p1305_encrypt" [expr.var "out"; expr.var "pt"; expr.var "len"; expr.var "key"; expr.var "nonce"; expr.op bopname.add (expr.var "ws") (expr.literal 64)]);
    coq:(cmd.call [] "p1305_updpad" [expr.op bopname.add (expr.var "ws") (expr.literal 128); expr.op bopname.add (expr.var "ws") (expr.literal 148);
            expr.op bopname.add (expr.var "ws") (expr.literal 168); expr.op bopname.add (expr.var "ws") (expr.literal 188);
            expr.var "aad"; expr.var "alen"; expr.op bopname.add (expr.var "ws") (expr.literal 205); expr.op bopname.add (expr.var "ws") (expr.literal 222)]);
    coq:(cmd.call [] "p1305_updpad" [expr.op bopname.add (expr.var "ws") (expr.literal 128); expr.op bopname.add (expr.var "ws") (expr.literal 148);
            expr.op bopname.add (expr.var "ws") (expr.literal 168); expr.op bopname.add (expr.var "ws") (expr.literal 188);
            expr.var "out"; expr.var "len"; expr.op bopname.add (expr.var "ws") (expr.literal 205); expr.op bopname.add (expr.var "ws") (expr.literal 222)]);
    coq:(cmd.call [] "p1305_lens" [expr.op bopname.add (expr.var "ws") (expr.literal 128); expr.op bopname.add (expr.var "ws") (expr.literal 148);
            expr.op bopname.add (expr.var "ws") (expr.literal 168); expr.op bopname.add (expr.var "ws") (expr.literal 188);
            expr.op bopname.add (expr.var "ws") (expr.literal 239); expr.var "alen"; expr.var "len"]);
    coq:(cmd.call [] "p1305_finish" [expr.op bopname.add (expr.var "out") (expr.var "len"); expr.op bopname.add (expr.var "ws") (expr.literal 128);
            expr.op bopname.add (expr.var "ws") (expr.literal 188); expr.op bopname.add (expr.var "ws") (expr.literal 16)])))).

Section Proofs.
  Local Notation arr := (array ptsto (bits.of_Z 32 1)).
  Local Notation felem := Specs.Field.felem.
  Local Notation wsat ws c := (Zmod.add ws (bits.of_Z 32 c)).

  Theorem seal_ok (functions : Interface.map.rep) :
    Interface.map.get functions "chacha20_block" = Some ChaChaCtr.chacha20_block ->
    Interface.map.get functions "quarter" = Some ChaChaCtr.quarter ->
    Interface.map.get functions "p1305_zero17" = Some (snd zero17) ->
    Interface.map.get functions "p1305_load_block" = Some (snd load_block) ->
    Interface.map.get functions "p1305_step" = Some (snd step) ->
    Interface.map.get functions "p1305_clamp" = Some (snd clamp) ->
    Interface.map.get functions "p1305_blocks" = Some (snd blocks) ->
    Interface.map.get functions "p1305_finish" = Some (snd finish) ->
    Interface.map.get functions "p1305_xor" = Some (snd xor_fn) ->
    Interface.map.get functions "p1305_encrypt" = Some (snd encrypt_fn) ->
    Interface.map.get functions "p1305_updpad" = Some (snd updpad_fn) ->
    Interface.map.get functions "p1305_lens" = Some (snd lens_fn) ->
    Interface.map.get functions "aead_seal" = Some (snd seal_fn) ->
    Interface.map.get functions "fe1305_from_bytes" = Some fe1305_from_bytes ->
    Interface.map.get functions "fe1305_to_bytes" = Some fe1305_to_bytes ->
    Interface.map.get functions "fe1305_carry_add" = Some fe1305_carry_add ->
    Interface.map.get functions "fe1305_mul" = Some fe1305_mul ->
    forall (pout pkey pnonce paad palen ppt plen pws : bits 32)
           (ob tagb kb nnb aadb msgb otkb ksb accb rb tsb tb padb zbb lbb : list Init.Byte.byte) R tr mem,
      (arr pout ob * (arr (Zmod.add pout plen) tagb * (arr pkey kb * (arr pnonce nnb * (arr paad aadb * (arr ppt msgb *
        (arr pws otkb * (arr (wsat pws 64) ksb * (arr (wsat pws 128) accb * (arr (wsat pws 148) rb * (arr (wsat pws 168) tsb *
        (arr (wsat pws 188) tb * (arr (wsat pws 205) padb * (arr (wsat pws 222) zbb * (arr (wsat pws 239) lbb * R)))))))))))))))%sep mem ->
      length ob = length msgb -> length tagb = 16%nat -> length kb = 32%nat -> length nnb = 12%nat ->
      length otkb = 64%nat -> length ksb = 64%nat -> length accb = 20%nat -> length rb = 20%nat -> length tsb = 20%nat ->
      length tb = 17%nat -> length padb = 17%nat -> length zbb = 17%nat -> length lbb = 17%nat ->
      Zmod.unsigned plen = Z.of_nat (length msgb) -> Z.of_nat (length msgb) < 1000000 ->
      Zmod.unsigned palen = Z.of_nat (length aadb) -> Z.of_nat (length aadb) < 1000000 ->
      WeakestPrecondition.call functions "aead_seal" tr mem [pout; pkey; pnonce; paad; palen; ppt; plen; pws]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          exists ctb tagb', List.map byte.unsigned ctb = fst (P.aead_seal (List.map byte.unsigned kb) (List.map byte.unsigned nnb) (List.map byte.unsigned aadb) (List.map byte.unsigned msgb)) /\
            List.map byte.unsigned tagb' = snd (P.aead_seal (List.map byte.unsigned kb) (List.map byte.unsigned nnb) (List.map byte.unsigned aadb) (List.map byte.unsigned msgb)) /\
            exists otkb' ksb' accb' rb' tsb' tb' padb' zbb' lbb', length otkb' = 64%nat /\ length ksb' = 64%nat /\ length accb' = 20%nat /\ length rb' = 20%nat /\
              length tsb' = 20%nat /\ length tb' = 17%nat /\ length padb' = 17%nat /\ length zbb' = 17%nat /\ length lbb' = 17%nat /\
              (arr pout ctb * (arr (Zmod.add pout plen) tagb' * (arr pkey kb * (arr pnonce nnb * (arr paad aadb * (arr ppt msgb *
                (arr pws otkb' * (arr (wsat pws 64) ksb' * (arr (wsat pws 128) accb' * (arr (wsat pws 148) rb' * (arr (wsat pws 168) tsb' *
                (arr (wsat pws 188) tb' * (arr (wsat pws 205) padb' * (arr (wsat pws 222) zbb' * (arr (wsat pws 239) lbb' * R)))))))))))))))%sep mem').
  Proof.
    intros Hch Hq Hz Hlb Hs Hcl Hbl Hfin Hx Hen Hup Hle Hf Hfb Htb Hca Hmu pout pkey pnonce paad palen ppt plen pws ob tagb kb nnb aadb msgb otkb ksb accb rb tsb tb padb zbb lbb R tr mem Hm
      Hob Htag Hkb Hnnb Hotk Hks Hacc Hrb Hts Htb17 Hpad Hzb Hlbb Hn Hb Hna Hba.
    pose proof (chacha20_block_aizelin_closed functions Hch Hq) as Hc.
    unfold Semantics.call. do 3 eexists. split; [exact Hf|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    repeat straightline.
    assert (Hlen16 : (16 <= 64)%nat) by lia.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (Hc pws pkey _ pnonce otkb kb nnb _ _ _ _ _).
        refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); first [ ecancel_assumption | assumption ]. }
    intros tr1 mem1 rets1 (-> & -> & otk & Hm1 & Hlotk & Hotkv).
    eexists. split; [reflexivity|].
    repeat straightline.
    pose proof (arr_split3 pws otk 16 16 ltac:(lia)) as Esp. 
    assert (Hk16 : length (firstn 16 otk) = 16%nat) by (rewrite length_firstn; lia).
    pose proof Hm1 as Hm1b. seprewrite_in Esp Hm1b.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (clamp_ok functions Hcl (wsat pws 188) pws tb (firstn 16 otk) _ _ _); try assumption.
        { ecancel_assumption. } }
    intros tr2 mem2 rets2 (-> & -> & Hm2).
    eexists. split; [reflexivity|].
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (fe1305_from_bytes_Z functions Hfb (wsat pws 148) (wsat pws 188) rb (clampb (firstn 16 otk)) _ _ _); try assumption.
        { eexists. ecancel_assumption. }
        { eapply arr_to_wordmap; [ecancel_assumption | rewrite Hrb; vm_compute; discriminate]. }
        { apply length_clampb; exact Hk16. }
        { apply bib_clampb; exact Hk16. } }
    intros tr3 mem3 rets3 (-> & -> & Rv & HRv & HRvb & Hm3).
    eexists. split; [reflexivity|].
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (zero17_ok functions Hz (wsat pws 188) (clampb (firstn 16 otk)) _ _ _); [ecancel_assumption | apply length_clampb; exact Hk16]. }
    intros tr4 mem4 rets4 (-> & -> & Hm4).
    eexists. split; [reflexivity|].
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (fe1305_from_bytes_Z functions Hfb (wsat pws 128) (wsat pws 188) accb (repeat Byte.x00 17) _ _ _); try assumption.
        { eexists. ecancel_assumption. }
        { eapply arr_to_wordmap; [ecancel_assumption | rewrite Hacc; vm_compute; discriminate]. }
        { apply repeat_length. }
        { apply bib_zeros. } }
    intros tr5 mem5 rets5 (-> & -> & A0 & HA0 & HA0b & Hm5).
    eexists. split; [reflexivity|].
    repeat straightline.
    change (Z.of_nat (16 + 16)) with 32 in Hm5. change (Z.of_nat 16) with 16 in Hm5.
    assert (HO : List.map byte.unsigned otk = A.chacha20_block (List.map byte.unsigned kb) 0 (List.map byte.unsigned nnb)).
    { change (List.map byte.unsigned otk) with (List.map ChaChaBridge.bz otk). rewrite Hotkv.
      change (Zmod.unsigned (Zmod.of_Z (2 ^ 32) 0)) with 0. reflexivity. }
    set (K := List.map byte.unsigned kb) in *. set (NN := List.map byte.unsigned nnb) in *.
    set (AD := List.map byte.unsigned aadb) in *. set (M := List.map byte.unsigned msgb) in *.
    set (CT := A.chacha20_encrypt K 1 NN M).
    assert (HMr : forall x, In x M -> 0 <= x < 256).
    { intros x Hxx. subst M. apply in_map_iff in Hxx. destruct Hxx as (b & <- & _). pose proof (byte.unsigned_range b). change (2^8) with 256 in *. lia. }
    assert (HCTr : forall x, In x CT -> 0 <= x < 256) by (intros x Hxx; exact (enc_range K NN M HMr 1 x Hxx)).
    assert (HlCT : length CT = length msgb) by (subst CT; rewrite enc_len; [ subst M; apply length_map | subst K; rewrite length_map; assumption | subst NN; rewrite length_map; assumption ]).
    assert (HCTb : List.map byte.unsigned (List.map byte.of_Z CT) = CT) by (apply map_unsigned_of_Z; exact HCTr).
    assert (HlM : length M = length msgb) by (subst M; apply length_map).
    assert (HlAD : length AD = length aadb) by (subst AD; apply length_map).
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (encrypt_ok functions Hx Hen Hc pout ppt plen pkey pnonce (wsat pws 64) ob msgb kb nnb ksb _ _ _); try assumption.
        { ecancel_assumption. } }
    intros tr6 mem6 rets6 (-> & -> & ks6 & Hlks6 & Hm6).
    eexists. split; [reflexivity|].
    repeat straightline.
    set (ctb := List.map byte.of_Z CT) in *.
    assert (Hlctb : length ctb = length msgb) by (subst ctb; rewrite length_map; exact HlCT).
    assert (HStep : StepSpec functions) by exact (step_ok functions Hz Hlb Hs Hfb Hca Hmu).
    assert (HBl : BlocksSpec functions) by exact (blocks_ok functions Hs Hbl HStep).
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (updpad_ok functions Hz Hup Hx HStep HBl (wsat pws 128) (wsat pws 148) (wsat pws 168) (wsat pws 188) paad palen (wsat pws 205) (wsat pws 222) A0 Rv tsb (repeat Byte.x00 17) padb zbb aadb _ _ _); try assumption.
        { ecancel_assumption. }
        { apply repeat_length. } }
    intros tr7 mem7 rets7 (-> & -> & a7 & Ha7 & Hv7 & ts7 & tb7 & pad7 & zb7 & Hl7a & Hl7b & Hl7c & Hl7d & Hm7).
    eexists. split; [reflexivity|].
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (updpad_ok functions Hz Hup Hx HStep HBl (wsat pws 128) (wsat pws 148) (wsat pws 168) (wsat pws 188) pout plen (wsat pws 205) (wsat pws 222) a7 Rv ts7 tb7 pad7 zb7 ctb _ _ _); try assumption.
        { ecancel_assumption. }
        { rewrite Hn, Hlctb. reflexivity. }
        { rewrite Hlctb. exact Hb. } }
    intros tr8 mem8 rets8 (-> & -> & a8 & Ha8 & Hv8 & ts8 & tb8 & pad8 & zb8 & Hl8a & Hl8b & Hl8c & Hl8d & Hm8).
    eexists. split; [reflexivity|].
    repeat straightline.
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (lens_ok functions Hz Hle HStep (wsat pws 128) (wsat pws 148) (wsat pws 168) (wsat pws 188) (wsat pws 239) palen plen a8 Rv ts8 tb8 lbb _ _ _); try assumption.
        { ecancel_assumption. } }
    intros tr9 mem9 rets9 (-> & -> & a9 & Ha9 & Hv9 & ts9 & tb9 & lb9 & Hl9a & Hl9b & Hl9c & Hm9).
    eexists. split; [reflexivity|].
    repeat straightline.
    assert (Hk16s : length (firstn 16 (skipn 16 otk)) = 16%nat) by (rewrite length_firstn, length_skipn; lia).
    eapply WeakestPreconditionProperties.Proper_call.
    2:{ eapply (finish_ok functions Htb Hfin (Zmod.add pout plen) (wsat pws 128) (wsat pws 188) (wsat pws 16) a9 tagb tb9 (firstn 16 (skipn 16 otk)) _ _ _); try assumption.
        { ecancel_assumption. } }
    intros tr10 mem10 rets10 (-> & -> & tb10 & Hl10 & Hm10).
    eexists. split; [reflexivity|].
    pose proof (ws2bs_felem_length a9) as Hla9. pose proof (ws2bs_felem_length Rv) as HlRv.
    pose proof Hm10 as Hm10b. seprewrite_in (felem_to_bytearray (wsat pws 128) a9) Hm10b. seprewrite_in (felem_to_bytearray (wsat pws 148) Rv) Hm10b.
    assert (HCTb' : List.map byte.unsigned ctb = CT) by exact HCTb.
    assert (HkOK0 : forall x, In x (List.map byte.unsigned (firstn 16 otk)) -> 0 <= x < 256).
    { intros x Hxx. apply in_map_iff in Hxx. destruct Hxx as (b & <- & _). pose proof (byte.unsigned_range b). change (2^8) with 256 in *. lia. }
    assert (Hur : Zmod.unsigned (feval (felem_to_list Rv)) = P.poly1305_r (P.otk K NN)).
    { assert (Hnn : 0 <= A.le_to_Z (List.map byte.unsigned (firstn 16 otk))) by (apply le_to_Z_nonneg; intros x Hxx; apply HkOK0 in Hxx; lia).
      pose proof (land_mask_lt' _ Hnn) as Hl.
      rewrite HRv, clamp_val by exact Hk16. rewrite (Z.mod_small _ _ Hl).
      unfold P.poly1305_r, P.otk. rewrite <- firstn_map, HO, firstn_firstn. reflexivity. }
    assert (Hsv : A.le_to_Z (List.map byte.unsigned (firstn 16 (skipn 16 otk))) = P.poly1305_s (P.otk K NN)).
    { unfold P.poly1305_s, P.otk. rewrite <- firstn_map, <- skipn_map, HO. rewrite firstn_skipn_comm. reflexivity. }
    assert (Hu0 : Zmod.unsigned (feval (felem_to_list A0)) = 0).
    { rewrite HA0. assert (E : List.map byte.unsigned (repeat Byte.x00 17) = repeat 0 17) by (vm_compute; reflexivity).
      rewrite E, le_to_Z_zeros. reflexivity. }
    rewrite HCTb' in Hv8. rewrite Hur in Hv7, Hv8, Hv9. rewrite Hu0 in Hv7.
    rewrite Hv7 in Hv8. rewrite Hv8 in Hv9. rewrite Hn, Hna in Hv9.
    assert (Hua : Zmod.unsigned (feval (felem_to_list a9)) = P.poly1305_acc (P.poly1305_r (P.otk K NN)) (P.mac_data AD CT)).
    { transitivity (fold_left (acc_step (P.poly1305_r (P.otk K NN))) (A.chunk 16 (P.mac_data AD CT)) 0); [ | reflexivity].
      rewrite mac_fold, HlAD, HlCT. rewrite Hv9. unfold acc_step. reflexivity. }
    assert (Hrng : forall x, In x (A.Z_to_le (Zmod.unsigned (feval (felem_to_list a9)) + A.le_to_Z (List.map byte.unsigned (firstn 16 (skipn 16 otk)))) 16) -> 0 <= x < 256)
      by (intros x Hxx; eapply in_Z_to_le; exact Hxx).
    eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    exists ctb, (List.map byte.of_Z (A.Z_to_le (Zmod.unsigned (feval (felem_to_list a9)) + A.le_to_Z (List.map byte.unsigned (firstn 16 (skipn 16 otk)))) 16)).
    split.
    { rewrite HCTb'. reflexivity. }
    split.
    { rewrite map_unsigned_of_Z by exact Hrng. rewrite Hua, Hsv. reflexivity. }
    exists otk, ks6, (ws2bs (Z.to_nat (bytes_per_word 32)) (felem_to_list a9)), (ws2bs (Z.to_nat (bytes_per_word 32)) (felem_to_list Rv)), ts9, tb10, pad8, zb8, lb9.
    refine (conj Hlotk (conj Hlks6 (conj _ (conj _ (conj Hl9a (conj Hl10 (conj Hl8c (conj Hl8d (conj Hl9c _))))))))).
    3:{ assert (Hs32 : (16 + 16 <= length otk)%nat) by lia. seprewrite (arr_split3 pws otk 16 16 Hs32). change (Z.of_nat (16 + 16)) with 32; change (Z.of_nat 16) with 16. use_sep_assumption. cancel. }
    { rewrite Hla9. apply size_20. }
    { rewrite HlRv. apply size_20. }
Qed.
End Proofs.

Print Assumptions seal_ok.
