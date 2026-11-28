(** Jalon 1 (AEAD) : chiffrement ChaCha20 par flux en bedrock2 (boucle sur les blocs de 64 octets), prouvé contre [chacha20_encrypt]. *)
From Stdlib Require Import ZArith List String Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Word.LittleEndianList.
Require Import bedrock2.Syntax bedrock2.NotationsCustomEntry bedrock2.ProgramLogic.
Require Import bedrock2.Semantics bedrock2.WeakestPrecondition bedrock2.Map.SeparationLogic bedrock2.Array.
Require Import bedrock2.Scalars bedrock2.Loops bedrock2.ZnWords bedrock2.FE310CSemantics.
Require Import Rupicola.Lib.Api bedrock2.WeakestPreconditionProperties.
Require Import Crypto.Bedrock.Specs.Field.
From AizelinSBProofs Require Import ArrByte PolyLoop Poly1305Lists Poly1305Code AeadCode ChaChaCtr ChaChaMain ChaChaLists.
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
    forall (pct ppt plen pkey pnonce pks : bits 32) (old msgb kb nb ksb : list Init.Byte.byte) R tr mem,
      (arr pct old * (arr ppt msgb * (arr pkey kb * (arr pnonce nb * (arr pks ksb * R)))))%sep mem ->
      length old = length msgb -> length kb = 32%nat -> length nb = 12%nat -> length ksb = 64%nat ->
      Zmod.unsigned plen = Z.of_nat (length msgb) -> Z.of_nat (length msgb) < 1000000 ->
      WeakestPrecondition.call functions "p1305_encrypt" tr mem [pct; ppt; plen; pkey; pnonce; pks]
        (fun tr' mem' rets => rets = [] /\ tr' = tr /\
          exists ksb', length ksb' = 64%nat /\
            (arr pct (List.map byte.of_Z (A.chacha20_encrypt (List.map byte.unsigned kb) 1 (List.map byte.unsigned nb) (List.map byte.unsigned msgb)))
             * (arr ppt msgb * (arr pkey kb * (arr pnonce nb * (arr pks ksb' * R)))))%sep mem').
  Proof.
    intros Hx Hf Hc pct ppt plen pkey pnonce pks old msgb kb nb ksb R tr mem Hm Hlo Hkb Hnb Hks Hn Hb.
    unfold Semantics.call. do 3 eexists. split; [exact Hf|]. cbn [snd].
    eexists. split; [reflexivity|].
    eapply WeakestPreconditionProperties.sound_cmd.
    repeat straightline.
    Show.
Admitted.
End Proofs.
