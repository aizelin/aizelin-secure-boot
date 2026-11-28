(** Jalon 4 : scalaires modulo ℓ = 2^252 + 27742317777372353535851937790883648493, en bedrock2 (RV32IM).
    Un scalaire r < ℓ est rangé en 8 mots de 32 bits petit-boutistes à [pr] (r0 à pr, …, r7 à pr + 28).
    [sc_reduce] lit un entier petit-boutiste de [n] octets bit à bit, du poids fort au poids faible :
    r := 2r + bit, puis r := r - ℓ si r ≥ ℓ (r reste < ℓ). Limbes de ℓ : 0x5cf5d3ed, 0x5812631a, 0xa2f79cd6, 0x14def9de, 0, 0, 0, 0x10000000. *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** Un limbe de soustraction : (d, c') = (r - l - c, retenue sortante), c ∈ {0, 1}. *)
Definition sc_sub_limb := func! (r, l, c) ~> (d, c) {
  d = r - l;
  b1 = r < l;
  b2 = d < c;
  d = d - c;
  c = b1 | b2
}.

(** Un pas : bit [j] de l'entier petit-boutiste à [ph]. *)
Definition sc_step := func! (pr, ph, j) {
  b = (load1(ph + (j >> $3)) >> (j & $7)) & $1;
  r0 = load4(pr); r1 = load4(pr + $4); r2 = load4(pr + $8); r3 = load4(pr + $12);
  r4 = load4(pr + $16); r5 = load4(pr + $20); r6 = load4(pr + $24); r7 = load4(pr + $28);
  r7 = (r7 << $1) | (r6 >> $31);
  r6 = (r6 << $1) | (r5 >> $31);
  r5 = (r5 << $1) | (r4 >> $31);
  r4 = (r4 << $1) | (r3 >> $31);
  r3 = (r3 << $1) | (r2 >> $31);
  r2 = (r2 << $1) | (r1 >> $31);
  r1 = (r1 << $1) | (r0 >> $31);
  r0 = (r0 << $1) | b;
  unpack! t0, c = sc_sub_limb(r0, $1559614445, $0);
  unpack! t1, c = sc_sub_limb(r1, $1477600026, c);
  unpack! t2, c = sc_sub_limb(r2, $2734136534, c);
  unpack! t3, c = sc_sub_limb(r3, $350157278, c);
  unpack! t4, c = sc_sub_limb(r4, $0, c);
  unpack! t5, c = sc_sub_limb(r5, $0, c);
  unpack! t6, c = sc_sub_limb(r6, $0, c);
  unpack! t7, c = sc_sub_limb(r7, $268435456, c);
  if !c {
    r0 = t0; r1 = t1; r2 = t2; r3 = t3; r4 = t4; r5 = t5; r6 = t6; r7 = t7
  };
  store4(pr, r0); store4(pr + $4, r1); store4(pr + $8, r2); store4(pr + $12, r3);
  store4(pr + $16, r4); store4(pr + $20, r5); store4(pr + $24, r6); store4(pr + $28, r7)
}.

(** r := (entier de [n] octets à [ph]) mod ℓ, à [pr]. *)
Definition sc_reduce := func! (pr, ph, n) {
  store4(pr, $0); store4(pr + $4, $0); store4(pr + $8, $0); store4(pr + $12, $0);
  store4(pr + $16, $0); store4(pr + $20, $0); store4(pr + $24, $0); store4(pr + $28, $0);
  j = n << $3;
  while j {
    j = j - $1;
    sc_step(pr, ph, j)
  }
}.

(** 1 si les [n] octets à [pa] et à [pb] sont égaux, 0 sinon. *)
Definition bytes_eq := func! (pa, pb, n) ~> e {
  acc = $0;
  i = $0;
  while i < n {
    acc = acc | (load1(pa + i) ^ load1(pb + i));
    i = i + $1
  };
  e = acc == $0
}.
