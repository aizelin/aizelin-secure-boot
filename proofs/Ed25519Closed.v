(** Jalon 5.4 : fermeture de [ed25519_verify_correct] sur la table concrète [FT] ([Ed25519Table.v]) : [spec_of_ed25519_verify FT]
    sans hypothèse d'appelé. On enchaîne, dans l'ordre du graphe d'appels, les lemmes [_ok] des jalons 2 à 5 (chacun conditionnel
    à ses appelés), les spécifications [BinOp]/[UnOp] de fiat-crypto et les égalités [map.get FT f = Some f] (par [vm_compute]).
    Les applications sont explicites (pas de recherche automatique : une tentative échouée entre [bin_add] et [bin_mul] coûte
    des minutes de conversion).
    Jalon 6a (b1) : la table [FT] n'a plus [fe25519_carry_add] ni [fe25519_carry_sub] (code mort) ; aucune preuve de ce fichier ne les
    mentionnait, il compile tel quel sur la table réduite. *)
From Stdlib Require Import ZArith List String.
Require Import coqutil.Word.Bitwidth32 coqutil.Byte coqutil.Map.SortedListString.
Require Import Rupicola.Lib.Api.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Specs.Field.
Require Import Crypto.Bedrock.Field.Interface.Compilation2.
Require Import Crypto.Bedrock.End2End.X25519.Field25519.
From AizelinSB Require Sha512Main Sha512Prims Sha512Block Sha512Steps Sha512Sched Sha512Round Sha512Fold Sha512Compress Sha512Tail.
From AizelinSBProofs Require Import Sc25519 Bytes Ed25519Fe Ed25519Point Ed25519Pow Ed25519DecodeY Ed25519Recover Ed25519Decode
  Ed25519Smul Ed25519SmulLoop Ed25519Dbl3 Ed25519Peq Ed25519ScCheck Ed25519VerifyMem Ed25519VerifyPure Ed25519VfLeft Ed25519VfRight
  Ed25519VfHash Ed25519VfDecode Ed25519Verify Ed25519Sha512Bridge Ed25519VerifyFinal Ed25519Table.
Import ListNotations.
Local Open Scope string_scope.

Local Existing Instance field_parameters.
Local Existing Instance frep25519.
Local Existing Instance frep25519_ok.
Local Instance localsH32 : map.map string (bits 32) := SortedListString.map (bits 32).
Local Instance localsH32_ok : map.ok localsH32 := SortedListString.ok _.

(** [map.get FT f = Some f] : calcul. *)
Ltac get := unfold FT; vm_compute; reflexivity.

Section Closed.
  Context {ext_spec : Semantics.ExtSpec} {ext_spec_ok : Semantics.ext_spec.ok ext_spec}.
  Context {pick_sp : LeakageSemantics.PickSp}.

  (** ---- SHA-512 (jalon 2) ---- *)
  Lemma s_add64 : Sha512Prims.spec_of_add64 FT. Proof. refine (Sha512Prims.add64_ok FT _); get. Qed.
  Lemma s_bsig0 : Sha512Prims.spec_of_bsig0 FT. Proof. refine (Sha512Prims.bsig0_ok FT _); get. Qed.
  Lemma s_bsig1 : Sha512Prims.spec_of_bsig1 FT. Proof. refine (Sha512Prims.bsig1_ok FT _); get. Qed.
  Lemma s_ssig0 : Sha512Prims.spec_of_ssig0 FT. Proof. refine (Sha512Prims.ssig0_ok FT _); get. Qed.
  Lemma s_ssig1 : Sha512Prims.spec_of_ssig1 FT. Proof. refine (Sha512Prims.ssig1_ok FT _); get. Qed.
  Lemma s_be32 : Sha512Block.spec_of_be32 FT. Proof. refine (Sha512Block.be32_ok FT _); get. Qed.
  Lemma s_put_be32 : Sha512Tail.spec_of_put_be32 FT. Proof. refine (Sha512Tail.put_be32_ok FT _); get. Qed.
  Lemma s_pad_step : Sha512Tail.spec_of_pad_step FT. Proof. refine (Sha512Tail.pad_step_ok FT _); get. Qed.
  Lemma s_copy_step : Sha512Fold.spec_of_copy_step FT. Proof. refine (Sha512Fold.copy_step_ok FT _); get. Qed.
  Lemma s_copy_out : Sha512Tail.spec_of_copy_out FT.
  Proof. refine (Sha512Tail.copy_out_ok FT _ s_put_be32 s_put_be32); get. Qed.
  Lemma s_blk_step : Sha512Steps.spec_of_blk_step FT. Proof. refine (Sha512Steps.blk_step_ok FT _ s_be32); get. Qed.
  Lemma s_sched_step : Sha512Sched.spec_of_sched_step FT.
  Proof. refine (Sha512Sched.sched_step_ok FT _ s_ssig1 s_ssig0 s_add64 s_add64 s_add64); get. Qed.
  Lemma s_round_step : Sha512Round.spec_of_round_step FT.
  Proof. refine (Sha512Round.round_step_ok FT _ s_bsig1 s_add64 s_add64 s_add64 s_add64 s_bsig0 s_add64 s_add64 s_add64); get. Qed.
  Lemma s_fold_step : Sha512Fold.spec_of_fold_step FT. Proof. refine (Sha512Fold.fold_step_ok FT _ s_add64); get. Qed.
  Lemma s_compress : Sha512Compress.spec_of_compress FT.
  Proof. refine (Sha512Compress.compress_ok FT _ s_blk_step s_sched_step s_copy_step s_round_step s_fold_step); get. Qed.
  Lemma s_sha512 : Sha512Main.spec_of_sha512 FT.
  Proof. refine (Sha512Main.sha512_ok FT _ s_compress s_pad_step s_put_be32 s_put_be32 s_compress s_copy_out); get. Qed.

  (** ---- fiat-crypto (jalon 3) ---- *)
  Lemma s_bmul : spec_of_BinOp bin_mul FT. Proof. apply fe25519_mul_correct. get. Qed.
  Lemma s_badd : spec_of_BinOp bin_add FT. Proof. apply fe25519_add_correct. get. Qed.
  Lemma s_bsub : spec_of_BinOp bin_sub FT. Proof. apply fe25519_sub_correct. get. Qed.
  Lemma s_usq : spec_of_UnOp un_square FT. Proof. apply fe25519_square_correct. get. Qed.
  Lemma s_from_word : spec_of_from_word FT. Proof. apply fe25519_from_word_correct. get. Qed.
  Lemma s_felem_copy : spec_of_felem_copy FT. Proof. apply fe25519_copy_correct. get. Qed.

  (** ---- fonctions dérivées par Rupicola (jalon 4) ---- *)
  Lemma s_fe_x2pre : spec_of_fe_x2pre FT.
  Proof. refine (fe_x2pre_correct (locals:=localsH32) I FT _ s_usq s_bmul s_badd s_bsub s_from_word); get. Qed.
  Lemma s_fe_sq : spec_of_fe_sq FT. Proof. refine (fe_sq_correct (locals:=localsH32) I FT _ s_usq); get. Qed.
  Lemma s_fe_mul2 : spec_of_fe_mul2 FT. Proof. refine (fe_mul2_correct (locals:=localsH32) I FT _ s_bmul); get. Qed.
  Lemma s_fe_neg : spec_of_fe_neg FT. Proof. refine (fe_neg_correct (locals:=localsH32) I FT _ s_bmul s_bsub s_from_word); get. Qed.
  Lemma s_fe_copy1 : spec_of_fe_copy1 FT. Proof. refine (fe_copy1_correct (locals:=localsH32) I FT _ s_felem_copy); get. Qed.
  Lemma s_fe_const0 : spec_of_fe_const0 FT. Proof. refine (fe_const0_correct (locals:=localsH32) I FT _ s_from_word); get. Qed.
  Lemma s_fe_const1 : spec_of_fe_const1 FT. Proof. refine (fe_const1_correct (locals:=localsH32) I FT _ s_from_word); get. Qed.
  Lemma s_pow22523 : spec_of_pow22523 FT.
  Proof. refine (fe25519_pow22523_correct (locals:=localsH32) I FT _ s_usq s_bmul); get. Qed.
  Lemma s_ge_add : spec_of_ge_add FT. Proof. refine (ge_add_correct (locals:=localsH32) I FT _ s_bmul s_badd s_bsub); get. Qed.
  Lemma s_ge_dbl : spec_of_ge_dbl FT.
  Proof. refine (ge_dbl_correct (locals:=localsH32) I FT _ s_bmul s_badd s_bsub s_usq); get. Qed.
  Lemma s_ge_cache : spec_of_ge_cache FT. Proof. refine (ge_cache_correct (locals:=localsH32) I FT _ s_bmul s_badd); get. Qed.
  Lemma s_ge_copy : spec_of_ge_copy FT. Proof. refine (ge_copy_correct (locals:=localsH32) I FT _ s_felem_copy); get. Qed.
  Lemma s_ge_zero : spec_of_ge_zero FT. Proof. refine (ge_zero_correct (locals:=localsH32) I FT _ s_from_word); get. Qed.

  (** ---- scalaires, comparaison, points (jalons 4 et 5) ---- *)
  Lemma s_bytes_eq : spec_of_bytes_eq FT. Proof. refine (bytes_eq_ok FT _); get. Qed.
  Lemma s_sc_sub_limb : spec_of_sc_sub_limb FT. Proof. refine (sc_sub_limb_ok FT _); get. Qed.
  Lemma s_sc_step : spec_of_sc_step FT.
  Proof.
    refine (sc_step_ok FT _ s_sc_sub_limb s_sc_sub_limb s_sc_sub_limb s_sc_sub_limb s_sc_sub_limb s_sc_sub_limb s_sc_sub_limb
      s_sc_sub_limb); get.
  Qed.
  Lemma s_sc_reduce : spec_of_sc_reduce FT. Proof. refine (sc_reduce_ok FT _ s_sc_step); get. Qed.
  Lemma s_sc_check : spec_of_sc_check FT. Proof. refine (sc_check_ok FT _ s_sc_reduce s_bytes_eq); get. Qed.
  Lemma s_ge_dbl3 : spec_of_ge_dbl3 FT. Proof. refine (ge_dbl3_ok FT _ s_ge_dbl); get. Qed.
  Lemma s_ge_peq : spec_of_ge_peq FT. Proof. refine (ge_peq_ok FT _ s_fe_mul2 _ s_bytes_eq); get. Qed.
  Lemma s_ge_smul_step : spec_of_ge_smul_step FT. Proof. refine (ge_smul_step_ok FT _ s_ge_dbl s_ge_add s_ge_copy); get. Qed.
  Lemma s_ge_smul : spec_of_ge_smul FT. Proof. refine (ge_smul_ok FT _ s_ge_zero s_ge_smul_step); get. Qed.
  Lemma s_ge_decode_y : spec_of_ge_decode_y FT. Proof. refine (ge_decode_y_ok FT _ _ _ s_bytes_eq); get. Qed.
  Lemma s_ge_recover_x : spec_of_ge_recover_x FT.
  Proof.
    refine (ge_recover_x_ok FT _ s_fe_x2pre _ s_usq s_bmul s_fe_mul2 s_fe_const0 _ s_bytes_eq s_pow22523 s_fe_sq s_fe_copy1
      s_fe_neg); get.
  Qed.
  Lemma s_ge_decode : spec_of_ge_decode FT.
  Proof. refine (ge_decode_ok FT _ s_ge_decode_y s_ge_recover_x s_fe_copy1 s_fe_const1 s_fe_mul2); get. Qed.
  Lemma s_vf_decode : spec_of_vf_decode FT. Proof. refine (vf_decode_ok FT _ s_ge_decode s_fe_const0 s_ge_cache); get. Qed.
  Lemma s_vf_right : spec_of_vf_right FT.
  Proof. refine (vf_right_ok FT _ s_ge_smul s_fe_const0 s_ge_cache s_ge_add s_ge_dbl3); get. Qed.
  Lemma s_vf_left : spec_of_vf_left FT. Proof. refine (vf_left_ok FT _ s_ge_smul s_ge_dbl3); get. Qed.

  Lemma sha_fs_in_FT : forall f x, In (f, x) sha_fs -> map.get FT f = Some x.
  Proof.
    intros f x H. unfold sha_fs in H. cbn in H.
    repeat (destruct H as [H | H]; [injection H as <- <-; get |]); contradiction.
  Qed.

  (** Théorème final : la spécification de [ed25519_verify] sur la table concrète, sans hypothèse d'appelé. *)
  Theorem ed25519_verify_closed : spec_of_ed25519_verify FT.
  Proof.
    eapply ed25519_verify_correct.
    - get.
    - get.
    - exact sha_fs_in_FT.
    - exact s_sha512.
    - exact s_sc_reduce.
    - exact s_sc_check.
    - exact s_vf_decode.
    - exact s_vf_right.
    - exact s_vf_left.
    - exact s_ge_peq.
  Qed.
End Closed.

Print Assumptions ed25519_verify_closed.
