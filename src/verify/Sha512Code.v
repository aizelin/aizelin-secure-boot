(** SHA-512 (FIPS 180-4) en bedrock2, pour RV32IM.
    Un mot de 64 bits est une paire de mots de 32 bits (haut, bas) ; en mémoire, le haut est à l'adresse [a] et le bas à [a + 4].
    Les boucles n'ont pas de variable locale propre : leur corps est un appel de fonction (ce qui fixe l'ensemble des locales
    à l'entrée de la boucle). *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** Somme modulo 2^64. *)
Definition add64 := func! (ah, al, bh, bl) ~> (rh, rl) {
  rl = al + bl;
  c = rl < al;
  rh = ah + bh + c
}.

(** Σ0, Σ1, σ0, σ1 (FIPS 180-4 §4.1.3) ; rotr 34 = échange puis rotr 2, etc. *)
Definition bsig0 := func! (h, l) ~> (rh, rl) {
  rh = ((h >> $28) | (l << $4)) ^ ((l >> $2) | (h << $30)) ^ ((l >> $7) | (h << $25));
  rl = ((l >> $28) | (h << $4)) ^ ((h >> $2) | (l << $30)) ^ ((h >> $7) | (l << $25))
}.

Definition bsig1 := func! (h, l) ~> (rh, rl) {
  rh = ((h >> $14) | (l << $18)) ^ ((h >> $18) | (l << $14)) ^ ((l >> $9) | (h << $23));
  rl = ((l >> $14) | (h << $18)) ^ ((l >> $18) | (h << $14)) ^ ((h >> $9) | (l << $23))
}.

Definition ssig0 := func! (h, l) ~> (rh, rl) {
  rh = ((h >> $1) | (l << $31)) ^ ((h >> $8) | (l << $24)) ^ (h >> $7);
  rl = ((l >> $1) | (h << $31)) ^ ((l >> $8) | (h << $24)) ^ ((l >> $7) | (h << $25))
}.

Definition ssig1 := func! (h, l) ~> (rh, rl) {
  rh = ((h >> $19) | (l << $13)) ^ ((l >> $29) | (h << $3)) ^ (h >> $6);
  rl = ((l >> $19) | (h << $13)) ^ ((h >> $29) | (l << $3)) ^ ((l >> $6) | (h << $26))
}.

(** Mot de 32 bits lu en grand-boutiste. *)
Definition be32 := func! (p) ~> v {
  v = (load1(p) << $24) | (load1(p + $1) << $16) | (load1(p + $2) << $8) | load1(p + $3)
}.

(** Mot de 32 bits écrit en grand-boutiste. *)
Definition put_be32 := func! (p, v) {
  store1(p, v >> $24);
  store1(p + $1, v >> $16);
  store1(p + $2, v >> $8);
  store1(p + $3, v)
}.

(** W[t] (t < 16) : mot de 64 bits grand-boutiste du bloc. *)
Definition blk_step := func! (wp, bp, t) {
  unpack! h = be32(bp + t * $8);
  unpack! l = be32(bp + t * $8 + $4);
  store4(wp + t * $8, h);
  store4(wp + t * $8 + $4, l)
}.

(** W[t] = σ1(W[t-2]) + W[t-7] + σ0(W[t-15]) + W[t-16] (t >= 16). *)
Definition sched_step := func! (wp, t) {
  unpack! s1h, s1l = ssig1(load4(wp + t * $8 - $16), load4(wp + t * $8 - $12));
  unpack! s0h, s0l = ssig0(load4(wp + t * $8 - $120), load4(wp + t * $8 - $116));
  unpack! xh, xl = add64(s1h, s1l, load4(wp + t * $8 - $56), load4(wp + t * $8 - $52));
  unpack! yh, yl = add64(s0h, s0l, load4(wp + t * $8 - $128), load4(wp + t * $8 - $124));
  unpack! zh, zl = add64(xh, xl, yh, yl);
  store4(wp + t * $8, zh);
  store4(wp + t * $8 + $4, zl)
}.

(** Une ronde (§6.4.2) sur l'état [sp] (a, b, c, d, e, f, g, h : 8 mots de 64 bits). *)
Definition round_step := func! (sp, wp, kp, t) {
  ah = load4(sp); al = load4(sp + $4);
  eh = load4(sp + $32); el = load4(sp + $36);
  fh = load4(sp + $40); fl = load4(sp + $44);
  gh = load4(sp + $48); gl = load4(sp + $52);
  unpack! s1h, s1l = bsig1(eh, el);
  chh = gh ^ (eh & (fh ^ gh));
  chl = gl ^ (el & (fl ^ gl));
  unpack! x1h, x1l = add64(load4(sp + $56), load4(sp + $60), s1h, s1l);
  unpack! x2h, x2l = add64(chh, chl, load4(kp + t * $8), load4(kp + t * $8 + $4));
  unpack! x3h, x3l = add64(x1h, x1l, x2h, x2l);
  unpack! t1h, t1l = add64(x3h, x3l, load4(wp + t * $8), load4(wp + t * $8 + $4));
  unpack! s0h, s0l = bsig0(ah, al);
  bh = load4(sp + $8); bl = load4(sp + $12);
  ch = load4(sp + $16); cl = load4(sp + $20);
  majh = (ah & bh) ^ (ch & (ah ^ bh));
  majl = (al & bl) ^ (cl & (al ^ bl));
  unpack! t2h, t2l = add64(s0h, s0l, majh, majl);
  unpack! nah, nal = add64(t1h, t1l, t2h, t2l);
  unpack! neh, nel = add64(load4(sp + $24), load4(sp + $28), t1h, t1l);
  store4(sp + $56, gh); store4(sp + $60, gl);
  store4(sp + $48, fh); store4(sp + $52, fl);
  store4(sp + $40, eh); store4(sp + $44, el);
  store4(sp + $32, neh); store4(sp + $36, nel);
  store4(sp + $24, ch); store4(sp + $28, cl);
  store4(sp + $16, bh); store4(sp + $20, bl);
  store4(sp + $8, ah); store4(sp + $12, al);
  store4(sp, nah); store4(sp + $4, nal)
}.

(** sp[i] = hp[i] (copie d'un mot de 64 bits). *)
Definition copy_step := func! (sp, hp, i) {
  h = load4(hp + i * $8);
  l = load4(hp + i * $8 + $4);
  store4(sp + i * $8, h);
  store4(sp + i * $8 + $4, l)
}.

(** hp[i] += sp[i] (modulo 2^64). *)
Definition fold_step := func! (hp, sp, i) {
  unpack! rh, rl = add64(load4(hp + i * $8), load4(hp + i * $8 + $4), load4(sp + i * $8), load4(sp + i * $8 + $4));
  store4(hp + i * $8, rh);
  store4(hp + i * $8 + $4, rl)
}.

(** Compression d'un bloc de 128 octets [bp] dans l'état de hachage [hp] (8 mots de 64 bits) ;
    [wp] : 640 octets (échéancier), [sp] : 64 octets (état de travail), [kp] : les 80 constantes K (640 octets). *)
Definition compress := func! (hp, bp, wp, sp, kp) {
  t = $0;
  while t < $16 { blk_step(wp, bp, t); t = t + $1 };
  while t < $80 { sched_step(wp, t); t = t + $1 };
  t = $0;
  while t < $8 { copy_step(sp, hp, t); t = t + $1 };
  t = $0;
  while t < $80 { round_step(sp, wp, kp, t); t = t + $1 };
  t = $0;
  while t < $8 { fold_step(hp, sp, t); t = t + $1 }
}.

(** Octet [t] du bloc final : octet du message, puis 0x80, puis des zéros. *)
Definition pad_step := func! (tmp, src, t, r) {
  if (t < r) {
    store1(tmp + t, load1(src + t))
  } else if (t == r) {
    store1(tmp + t, $128)
  } else {
    store1(tmp + t, $0)
  }
}.

(** SHA-512 d'un message de [len] octets (len < 2^32) à l'adresse [msg] ; condensat de 64 octets écrit à [out].
    [kp] : constantes K (640 octets, en lecture) ; [wp] : 640 octets, [sp] : 64 octets, [hp] : 64 octets,
    [tmp] : 256 octets (blocs finaux), tous en écriture, disjoints. *)
Definition sha512 := func! (msg, len, out, wp, sp, kp, hp, tmp) {
  store4(hp, $0x6a09e667); store4(hp + $4, $0xf3bcc908);
  store4(hp + $8, $0xbb67ae85); store4(hp + $12, $0x84caa73b);
  store4(hp + $16, $0x3c6ef372); store4(hp + $20, $0xfe94f82b);
  store4(hp + $24, $0xa54ff53a); store4(hp + $28, $0x5f1d36f1);
  store4(hp + $32, $0x510e527f); store4(hp + $36, $0xade682d1);
  store4(hp + $40, $0x9b05688c); store4(hp + $44, $0x2b3e6c1f);
  store4(hp + $48, $0x1f83d9ab); store4(hp + $52, $0xfb41bd6b);
  store4(hp + $56, $0x5be0cd19); store4(hp + $60, $0x137e2179);
  n = len >> $7;
  r = len & $127;
  nb = $1 + ($111 < r);
  tl = nb << $7;
  t = $0;
  while t < n { compress(hp, msg + (t << $7), wp, sp, kp); t = t + $1 };
  base = msg + (n << $7);
  t = $0;
  while t < tl { pad_step(tmp, base, t, r); t = t + $1 };
  put_be32(tmp + tl - $8, len >> $29);
  put_be32(tmp + tl - $4, len << $3);
  t = $0;
  while t < nb { compress(hp, tmp + (t << $7), wp, sp, kp); t = t + $1 };
  t = $0;
  while t < $8 { copy_out(out, hp, t); t = t + $1 }
}.

(** Mot de 64 bits [t] de l'état, écrit en grand-boutiste à [out + 8 t]. *)
Definition copy_out := func! (out, hp, t) {
  h = load4(hp + t * $8);
  l = load4(hp + t * $8 + $4);
  put_be32(out + t * $8, h);
  put_be32(out + t * $8 + $4, l)
}.
