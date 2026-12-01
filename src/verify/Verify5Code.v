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

(** ---- Jalon 5.3 : [ed25519_verify] (RFC 8032 §5.1.7, équation avec cofacteur), en sous-fonctions pour que chaque preuve
    ne manie qu'une quinzaine de prédicats de séparation.

    Plan mémoire. [pC] (280 octets) : d à +0, sqrt(-1) à +40, point de base « en cache » (X, Y, Z, T, K) à +80.
    [pW] (3 328 octets) : sc_check +0 (8 mots), k +32 (8 mots), L +64 (160), R +224 (160), Acc +384 (200), A en cache +584 (200),
    travail de [ge_decode] +784 (336), travail de [ge_peq] +1120 (144), SHA-512 : W +1264 (640), S +1904 (64), K +1968 (640),
    H +2608 (64), tampon +2672 (256), sortie +2928 (64), travail du second [ge_decode] +2992 (336). *)

(** L := 8·[S]B (S : 32 octets à [pS]). *)
Definition vf_left := func! (pL, pS, pC) {
  ge_smul(pL, pC + $80, pC, pS);
  ge_dbl3(pC, pL)
}.

(** R := 8·(R + [k]A) : A en cache à [pA], k (32 octets) à [pk], Acc (200 octets) à [pAcc], R (160 octets) à [pR]. *)
Definition vf_right := func! (pR, pA, pAcc, pk, pC) {
  ge_smul(pAcc, pA, pC, pk);
  fe_const0(pAcc + $160);
  ge_cache(pC, pAcc + $120, pAcc + $160);
  ge_add(pR, pR + $40, pR + $80, pR + $120, pAcc, pAcc + $40, pAcc + $80, pAcc + $160);
  ge_dbl3(pC, pR)
}.

(** k := SHA-512(tampon) mod ℓ, 8 mots à [pW + 32]. *)
Definition vf_hash := func! (pbuf, len, pW) {
  sha512(pbuf, len, pW + $2928, pW + $1264, pW + $1904, pW + $1968, pW + $2608, pW + $2672);
  sc_reduce(pW + $32, pW + $2928, $64)
}.

(** Décodage de A (octets 32..63 du tampon, mis en cache à +584) et de R (octets 0..31, à +224). *)
Definition vf_decode := func! (pbuf, pC, pW) ~> ok {
  unpack! okA = ge_decode(pW + $584, pbuf + $32, pC, pW + $784);
  fe_const0(pW + $584 + $160);
  ge_cache(pC, pW + $584 + $120, pW + $584 + $160);
  unpack! okR = ge_decode(pW + $224, pbuf, pC, pW + $2992);
  ok = okA & okR
}.

(** Vérification : tampon R ‖ A ‖ M de [len] octets à [pbuf] (len ≥ 64), S (32 octets) à [pS], constantes à [pC], travail à [pW]. *)
Definition ed25519_verify := func! (pbuf, len, pS, pC, pW) ~> ok {
  unpack! okS = sc_check(pW, pS);
  unpack! okD = vf_decode(pbuf, pC, pW);
  vf_hash(pbuf, len, pW);
  vf_right(pW + $224, pW + $584, pW + $384, pW + $32, pC);
  vf_left(pW + $64, pS, pC);
  unpack! e = ge_peq(pW + $64, pW + $224, pW + $1120);
  ok = (okS & okD) & e
}.
