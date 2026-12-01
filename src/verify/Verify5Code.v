(** Jalon 5 : briques de [verify] en bedrock2 (RV32IM) ; voir [docs/jalon5-plan.md]. *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** Contrôle S < ℓ pour les 32 octets petit-boutistes à [ps] : [pr] (8 mots, 32 octets) reçoit S mod ℓ
    ([sc_reduce]), puis [ok] = 1 si ces 32 octets égalent ceux de S, c'est-à-dire si S mod ℓ = S, c'est-à-dire si S < ℓ. *)
Definition sc_check := func! (pr, ps) ~> ok {
  sc_reduce(pr, ps, $32);
  unpack! ok = bytes_eq(pr, ps, $32)
}.
