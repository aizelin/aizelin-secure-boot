(** Jalon 1 : le bloc ChaCha20 de fiat-crypto, compilé par bedrock2 (compteur en argument, voir tools/patch_chacha20_ctr.py), calcule
    [spec/ChaCha20.v] : pour tout compteur 32 bits, toute clé de 32 octets et tout nonce de 12 octets. *)
From Stdlib Require Import ZArith List Lia.
Require Import Rupicola.Lib.Api.
Require Import bedrock2.FE310CSemantics.
Require Import coqutil.Byte bedrock2.WeakestPreconditionProperties.
From AizelinSBProofs Require Import ChaChaCtr ChaChaBridge.
From AizelinSB Require ChaCha20.
Import ListNotations.

Local Notation "m =* P" := ((P%sep) m) (at level 70, only parsing).
Local Notation "xs $@ a" := (Array.array ptsto (bits.of_Z _ 1) a xs) (at level 10, format "xs $@ a").

Definition spec_chacha20_aizelin : spec_of "chacha20_block" :=
  fnspec! "chacha20_block" out key ctr nonce / (pt k n : list Byte.byte) (R Rk Rn : mem -> Prop),
    { requires t m :=
        m =* pt$@out * R /\ length pt = 64%nat /\
        m =* k$@key * Rk /\ length k = 32%nat /\
        m =* n$@nonce * Rn /\ length n = 12%nat;
      ensures T m := T = t /\ exists ct, m =* ct$@out * R /\ length ct = 64%nat /\
        List.map ChaChaBridge.bz ct
        = AizelinSB.ChaCha20.chacha20_block (List.map ChaChaBridge.bz k) (Zmod.unsigned ctr) (List.map ChaChaBridge.bz n) }.

Theorem chacha20_block_aizelin functions :
  map.get functions "chacha20_block" = Some chacha20_block ->
  spec_of_quarter functions -> spec_chacha20_aizelin functions.
Proof.
  intros Hf Hq. pose proof (chacha20_block_body_correct I functions Hf Hq) as Hs.
  unfold spec_chacha20_aizelin, spec_of_chacha20 in *. cbv beta in *.
  intros out key ctr nonce pt k n R Rk Rn t m Hpre.
  specialize (Hs out key ctr nonce pt k n R Rk Rn t m Hpre).
  eapply WeakestPreconditionProperties.Proper_call; [|exact Hs].
  intros T m0 rets (Hr & HT & ct & Hm & Hl & Hct). 
  repeat split; try assumption. exists ct. repeat split; try assumption.
  rewrite Hct. destruct Hpre as (_ & _ & _ & Hk & _ & Hn).
  apply ChaChaBridge.chacha20_block_bridge; try assumption.
  pose proof (Zmod.unsigned_range ctr). cbn in *. lia.
Qed.

Check quarter_body_correct.

Theorem chacha20_block_aizelin_closed functions :
  map.get functions "chacha20_block" = Some chacha20_block ->
  map.get functions "quarter" = Some quarter ->
  spec_chacha20_aizelin functions.
Proof.
  intros Hf Hq. apply chacha20_block_aizelin; [exact Hf|].
  exact (quarter_body_correct I functions Hq).
Qed.

Print Assumptions chacha20_block_aizelin_closed.
