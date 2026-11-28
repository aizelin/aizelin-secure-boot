(** Jalon 4 : code bedrock2 écrit à la main (le code dérivé par Rupicola est dans [proofs/Ed25519Point.v] et [Ed25519Pow.v]).
    Un élément du corps occupe 40 octets (10 mots de 32 bits, représentation de fiat-crypto) ; un point R en coordonnées
    étendues occupe 160 octets (X, Y, Z, T à +0, +40, +80, +120) ; un point P « en cache » 200 octets (X, Y, Z, T, K = 2·d·T). *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** Un pas de la multiplication scalaire (bit [i] de l'entier petit-boutiste à [pk], [st] = 1 dès le premier bit 1) :
    si [st], R := 2R ; puis si le bit vaut 1 : R := R + P si [st], sinon R := P et [st] := 1. *)
Definition ge_smul_step := func! (pR, pP, pD, pk, i, st) ~> st {
  b = (load1(pk + (i >> $3)) >> (i & $7)) & $1;
  if st { ge_dbl(pD, pR, pR + $40, pR + $80, pR + $120) };
  if b {
    if st { ge_add(pR, pR + $40, pR + $80, pR + $120, pP, pP + $40, pP + $80, pP + $160) }
    else {
      ge_copy(pR, pR + $40, pR + $80, pR + $120, pP, pP + $40, pP + $80, pP + $120);
      st = $1
    }
  }
}.

(** R := [k]P pour l'entier [k] de 32 octets à [pk] (doublement-addition de gauche à droite, comme [Ed25519.pmul]). *)
Definition ge_smul := func! (pR, pP, pD, pk) {
  ge_zero(pR, pR + $40, pR + $80, pR + $120);
  st = $0;
  i = $256;
  while i {
    i = i - $1;
    unpack! st = ge_smul_step(pR, pP, pD, pk, i, st)
  }
}.

(** Ordonnée d'un point (RFC 8032 §5.1.3) : 32 octets s à [ps], tampon de 32 octets à [pB].
    Y := (s mod 2^255) mod p, [sign] = bit 255, [ok] = 1 si s mod 2^255 < p. Le bit 255 est effacé le temps de
    [fe25519_from_bytes], puis l'octet est remis : s est inchangé. *)
Definition ge_decode_y := func! (pY, ps, pB) ~> (ok, sign) {
  b31 = load1(ps + $31);
  sign = b31 >> $7;
  store1(ps + $31, b31 & $127);
  fe25519_from_bytes(pY, ps);
  fe25519_to_bytes(pB, pY);
  unpack! ok = bytes_eq(ps, pB, $32);
  store1(ps + $31, b31)
}.

(** Abscisse (RFC 8032 §5.1.3) : X à [pX] depuis Y à [pY] et le bit [sign] ; d à [pC], sqrt(-1) à [pC + 40] ;
    zone de travail à [pW] (224 octets) : S0 +0, S1 +40, S2 +80, S3 +120 (éléments), B1 +160, B2 +192 (32 octets).
    x² dans S3 ; les deux racines candidates sont calculées, puis choisies par copie. *)
Definition ge_recover_x := func! (pX, pY, pC, pW, sign) ~> ok {
  fe_x2pre(pC, pY, pW, pW + $40);
  fe25519_inv(pW + $80, pW + $40);
  fe_mul2(pW, pW + $80, pW + $120);
  fe_const0(pW);
  fe25519_to_bytes(pW + $160, pW);
  fe25519_to_bytes(pW + $192, pW + $120);
  unpack! z = bytes_eq(pW + $192, pW + $160, $32);
  fe25519_pow22523(pX, pW + $120);
  fe_sq(pX, pW);
  fe25519_to_bytes(pW + $160, pW);
  unpack! e1 = bytes_eq(pW + $160, pW + $192, $32);
  fe_mul2(pX, pC + $40, pW + $40);
  fe_sq(pW + $40, pW);
  fe25519_to_bytes(pW + $160, pW);
  unpack! e2 = bytes_eq(pW + $160, pW + $192, $32);
  if !e1 { fe_copy1(pW + $40, pX) };
  fe_neg(pX, pW + $80);
  fe25519_to_bytes(pW + $160, pX);
  par = load1(pW + $160) & $1;
  if (par ^ sign) { fe_copy1(pW + $80, pX) };
  ok = (e1 | e2) & ((z & sign) ^ $1)
}.

(** Décodage d'un point : 32 octets à [ps] ; R = (x, y, 1, x·y) à [pR] (160 octets) ; zone de travail à [pT] (336 octets :
    Y +0, X +40, travail de [ge_recover_x] +80, tampon de [ge_decode_y] +304). Rend 1 si le décodage réussit
    (alors R est le point décodé), 0 sinon. *)
Definition ge_decode := func! (pR, ps, pC, pT) ~> ok {
  unpack! ok1, sign = ge_decode_y(pT, ps, pT + $304);
  unpack! ok2 = ge_recover_x(pT + $40, pT, pC, pT + $80, sign);
  fe_copy1(pT + $40, pR);
  fe_copy1(pT, pR + $40);
  fe_const1(pR + $80);
  fe_mul2(pT + $40, pT, pR + $120);
  ok = ok1 & ok2
}.
