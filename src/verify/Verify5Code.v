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

(** Multiplication par 8 (cofacteur) : R := 8·R par trois doublements ; la constante d est à [pD], R (X, Y, Z, T à +0, +40, +80, +120) à [pR]. *)
Definition ge_dbl3 := func! (pD, pR) {
  ge_dbl(pD, pR, pR + $40, pR + $80, pR + $120);
  ge_dbl(pD, pR, pR + $40, pR + $80, pR + $120);
  ge_dbl(pD, pR, pR + $40, pR + $80, pR + $120)
}.

(** Égalité projective de deux points (RFC 8032 §5.1.4) : P à [pP], Q à [pQ] (X, Y, Z, T à +0, +40, +80, +120) ;
    zone de travail à [pW] (144 octets : U0 +0 et U1 +40 éléments, B0 +80 et B1 +112 de 32 octets).
    [ok] = 1 si X1·Z2 = X2·Z1 et Y1·Z2 = Y2·Z1 (comparaison des encodages canoniques de 32 octets). *)
Definition ge_peq := func! (pP, pQ, pW) ~> ok {
  fe_mul2(pP, pQ + $80, pW);
  fe_mul2(pQ, pP + $80, pW + $40);
  fe25519_to_bytes(pW + $80, pW);
  fe25519_to_bytes(pW + $112, pW + $40);
  unpack! e1 = bytes_eq(pW + $80, pW + $112, $32);
  fe_mul2(pP + $40, pQ + $80, pW);
  fe_mul2(pQ + $40, pP + $80, pW + $40);
  fe25519_to_bytes(pW + $80, pW);
  fe25519_to_bytes(pW + $112, pW + $40);
  unpack! e2 = bytes_eq(pW + $80, pW + $112, $32);
  ok = e1 & e2
}.
