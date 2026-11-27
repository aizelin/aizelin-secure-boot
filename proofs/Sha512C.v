(** Sortie C du code bedrock2 (back-end ToCString), pour le test croisé sur les vecteurs FIPS. *)
Require Import bedrock2.ToCString bedrock2.Syntax coqutil.Macros.WithBaseName.
Require Import Coq.Strings.String Coq.Lists.List.
From AizelinSB Require Import Sha512 Sha512Code.
Require Import Coq.ZArith.ZArith.
Import ListNotations.
Local Open Scope string_scope.
Definition prog : list (string * Syntax.func) :=
  [("add64", add64); ("bsig0", bsig0); ("bsig1", bsig1); ("ssig0", ssig0); ("ssig1", ssig1); ("be32", be32);
   ("put_be32", put_be32); ("blk_step", blk_step); ("sched_step", sched_step); ("round_step", round_step);
   ("copy_step", copy_step); ("fold_step", fold_step); ("compress", compress); ("pad_step", pad_step);
   ("copy_out", copy_out); ("sha512", sha512)].
Redirect "sha512_c_out" Compute (ToCString.c_module prog).
Redirect "sha512_k_out" Compute (map (fun z => (z / 4294967296, z mod 4294967296)%Z) Sha512.K).
Redirect "sha512_h_out" Compute (Sha512.sha512 []).
Redirect "sha512_h2_out" Compute (Sha512.sha512 [97%Z; 98%Z; 99%Z]).
