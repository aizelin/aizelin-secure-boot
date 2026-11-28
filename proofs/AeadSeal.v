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
    Show.
Admitted.
End Proofs.
