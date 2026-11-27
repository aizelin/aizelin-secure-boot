// Generated from Bedrock code. Avoid editing directly.
#include <stdint.h>
#include <string.h>
#include <assert.h>

#define BR_WORD_MAX UINTPTR_MAX
typedef uintptr_t br_word_t;
typedef intptr_t br_signed_t;

static_assert(sizeof(br_word_t) == sizeof(br_signed_t), "signed size");
static_assert(UINTPTR_MAX <= BR_WORD_MAX, "pointer fits in int");
static_assert(~(br_signed_t)0 == -(br_signed_t)1, "two's complement");

#if __STDC_VERSION__ >= 202311L && __has_include(<stdbit.h>)
  #include <stdbit.h>
  static_assert(__STDC_ENDIAN_NATIVE__ == __STDC_ENDIAN_LITTLE__, "little-endian");
#elif defined(__GNUC__) && defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__)
  static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "little-endian");
#elif defined(_MSC_VER) && !defined(__clang__) &&                              \
    (defined(_M_IX86) || defined(_M_X64) || defined(_M_ARM) || defined(_M_ARM64))
  // these MSVC targets are little-endian
#else
  #error "failed to confirm that target is little-endian"
#endif

// "An object shall have its stored value accessed only ... a character type."
static inline br_word_t _br_load1(br_word_t a) {
  return *((uint8_t *)a);
}

static inline br_word_t _br_load2(br_word_t a) {
  uint16_t r = 0;
  memcpy(&r, (void *)a, sizeof(r));
  return r;
}

static inline br_word_t _br_load4(br_word_t a) {
  uint32_t r = 0;
  memcpy(&r, (void *)a, sizeof(r));
  return r;
}

static inline br_word_t _br_load(br_word_t a) {
  br_word_t r = 0;
  memcpy(&r, (void *)a, sizeof(r));
  return r;
}

static inline void _br_store1(br_word_t a, uint8_t v) {
  *((uint8_t *)a) = v;
}

static inline void _br_store2(br_word_t a, uint16_t v) {
  memcpy((void *)a, &v, sizeof(v));
}

static inline void _br_store4(br_word_t a, uint32_t v) {
  memcpy((void *)a, &v, sizeof(v));
}

static inline void _br_store(br_word_t a, br_word_t v) {
  memcpy((void *)a, &v, sizeof(v));
}

static inline br_word_t _br_mulhuu(br_word_t a, br_word_t b) {
  #if BR_WORD_MAX == UINT32_MAX
	  return ((uint64_t)a * b) >> 32;
  #elif BR_WORD_MAX == UINT64_MAX && (defined(__GNUC__) || defined(__clang__))
    return ((unsigned __int128)a * b) >> 64;
  #elif defined(_M_X64)
    uint64_t hi;
    _umul128(a, b, &hi);
    return hi;
  #elif defined(_M_ARM64)
    return __umulh(a, b);
  #else
    // See full_mul.v
    br_word_t hh, lh, hl, low, second_halfword_w_oflow, n, ll, M;
    n = ((((0u-(br_word_t)0x1)>>27)&0x3f)+0x1)>>1;
    M = ((br_word_t)0x1<<n)-0x1;
    ll = (a&M)*(b&M);
    lh = (a&M)*(b>>n);
    hl = (a>>n)*(b&M);
    hh = (a>>n)*(b>>n);
    second_halfword_w_oflow = ((ll>>n)+(lh&M))+(hl&M);
    return ((hh+(lh>>n))+(hl>>n))+(second_halfword_w_oflow>>n);
  #endif
}

static inline br_word_t _br_divu(br_word_t a, br_word_t b) {
  if (!b) return -1;
  return a/b;
}

static inline br_word_t _br_remu(br_word_t a, br_word_t b) {
  if (!b) return a;
  return a%b;
}

static br_word_t bsig0(br_word_t h, br_word_t l, br_word_t* _rh);
static br_word_t bsig1(br_word_t h, br_word_t l, br_word_t* _rh);
static br_word_t ssig0(br_word_t h, br_word_t l, br_word_t* _rh);
static br_word_t ssig1(br_word_t h, br_word_t l, br_word_t* _rh);
static br_word_t be32(br_word_t p);
static void put_be32(br_word_t p, br_word_t v);
static void blk_step(br_word_t wp, br_word_t bp, br_word_t t);
static void sched_step(br_word_t wp, br_word_t t);
static void round_step(br_word_t sp, br_word_t wp, br_word_t kp, br_word_t t);
static void copy_step(br_word_t sp, br_word_t hp, br_word_t i);
static void fold_step(br_word_t hp, br_word_t sp, br_word_t i);
static void compress(br_word_t hp, br_word_t bp, br_word_t wp, br_word_t sp, br_word_t kp);
static void pad_step(br_word_t tmp, br_word_t src, br_word_t t, br_word_t r);
static void copy_out(br_word_t out, br_word_t hp, br_word_t t);
static void sha512(br_word_t msg, br_word_t len, br_word_t out, br_word_t wp, br_word_t sp, br_word_t kp, br_word_t hp, br_word_t tmp);

br_word_t add64(br_word_t ah, br_word_t al, br_word_t bh, br_word_t bl, br_word_t* _rh) {
  br_word_t rl, rh, c;
  rl = al+bl;
  c = (br_word_t)(rl<al);
  rh = (ah+bh)+c;
  *_rh = rh;
  return rl;
}

static br_word_t bsig0(br_word_t h, br_word_t l, br_word_t* _rh) {
  br_word_t rh, rl;
  rh = (((h>>28)|(l<<4))^((l>>2)|(h<<30)))^((l>>7)|(h<<25));
  rl = (((l>>28)|(h<<4))^((h>>2)|(l<<30)))^((h>>7)|(l<<25));
  *_rh = rh;
  return rl;
}

static br_word_t bsig1(br_word_t h, br_word_t l, br_word_t* _rh) {
  br_word_t rh, rl;
  rh = (((h>>14)|(l<<18))^((h>>18)|(l<<14)))^((l>>9)|(h<<23));
  rl = (((l>>14)|(h<<18))^((l>>18)|(h<<14)))^((h>>9)|(l<<23));
  *_rh = rh;
  return rl;
}

static br_word_t ssig0(br_word_t h, br_word_t l, br_word_t* _rh) {
  br_word_t rh, rl;
  rh = (((h>>1)|(l<<31))^((h>>8)|(l<<24)))^(h>>7);
  rl = (((l>>1)|(h<<31))^((l>>8)|(h<<24)))^((l>>7)|(h<<25));
  *_rh = rh;
  return rl;
}

static br_word_t ssig1(br_word_t h, br_word_t l, br_word_t* _rh) {
  br_word_t rh, rl;
  rh = (((h>>19)|(l<<13))^((l>>29)|(h<<3)))^(h>>6);
  rl = (((l>>19)|(h<<13))^((h>>29)|(l<<3)))^((l>>6)|(h<<26));
  *_rh = rh;
  return rl;
}

static br_word_t be32(br_word_t p) {
  br_word_t v;
  v = ((((_br_load1(p))<<24)|((_br_load1(p+1))<<16))|((_br_load1(p+2))<<8))|(_br_load1(p+3));
  return v;
}

static void put_be32(br_word_t p, br_word_t v) {
  _br_store1(p, v>>24);
  _br_store1(p+1, v>>16);
  _br_store1(p+2, v>>8);
  _br_store1(p+3, v);
}

static void blk_step(br_word_t wp, br_word_t bp, br_word_t t) {
  br_word_t h, l;
  h = be32(bp+(t*8));
  l = be32((bp+(t*8))+4);
  _br_store4(wp+(t*8), h);
  _br_store4((wp+(t*8))+4, l);
}

static void sched_step(br_word_t wp, br_word_t t) {
  br_word_t s1h, s1l, s0h, s0l, xh, xl, yh, yl, zh, zl;
  s1l = ssig1(_br_load4((wp+(t*8))-16), _br_load4((wp+(t*8))-12), &s1h);
  s0l = ssig0(_br_load4((wp+(t*8))-120), _br_load4((wp+(t*8))-116), &s0h);
  xl = add64(s1h, s1l, _br_load4((wp+(t*8))-56), _br_load4((wp+(t*8))-52), &xh);
  yl = add64(s0h, s0l, _br_load4((wp+(t*8))-128), _br_load4((wp+(t*8))-124), &yh);
  zl = add64(xh, xl, yh, yl, &zh);
  _br_store4(wp+(t*8), zh);
  _br_store4((wp+(t*8))+4, zl);
}

static void round_step(br_word_t sp, br_word_t wp, br_word_t kp, br_word_t t) {
  br_word_t s1h, s1l, chh, chl, x1h, x1l, x2h, x2l, x3h, x3l, s0h, s0l, majh, majl, t2h, t2l, t1h, t1l, gh, gl, fh, fl, eh, el, neh, nel, ch, cl, bh, bl, ah, al, nah, nal;
  ah = _br_load4(sp);
  al = _br_load4(sp+4);
  eh = _br_load4(sp+32);
  el = _br_load4(sp+36);
  fh = _br_load4(sp+40);
  fl = _br_load4(sp+44);
  gh = _br_load4(sp+48);
  gl = _br_load4(sp+52);
  s1l = bsig1(eh, el, &s1h);
  chh = gh^(eh&(fh^gh));
  chl = gl^(el&(fl^gl));
  x1l = add64(_br_load4(sp+56), _br_load4(sp+60), s1h, s1l, &x1h);
  x2l = add64(chh, chl, _br_load4(kp+(t*8)), _br_load4((kp+(t*8))+4), &x2h);
  x3l = add64(x1h, x1l, x2h, x2l, &x3h);
  t1l = add64(x3h, x3l, _br_load4(wp+(t*8)), _br_load4((wp+(t*8))+4), &t1h);
  s0l = bsig0(ah, al, &s0h);
  bh = _br_load4(sp+8);
  bl = _br_load4(sp+12);
  ch = _br_load4(sp+16);
  cl = _br_load4(sp+20);
  majh = (ah&bh)^(ch&(ah^bh));
  majl = (al&bl)^(cl&(al^bl));
  t2l = add64(s0h, s0l, majh, majl, &t2h);
  nal = add64(t1h, t1l, t2h, t2l, &nah);
  nel = add64(_br_load4(sp+24), _br_load4(sp+28), t1h, t1l, &neh);
  _br_store4(sp+56, gh);
  _br_store4(sp+60, gl);
  _br_store4(sp+48, fh);
  _br_store4(sp+52, fl);
  _br_store4(sp+40, eh);
  _br_store4(sp+44, el);
  _br_store4(sp+32, neh);
  _br_store4(sp+36, nel);
  _br_store4(sp+24, ch);
  _br_store4(sp+28, cl);
  _br_store4(sp+16, bh);
  _br_store4(sp+20, bl);
  _br_store4(sp+8, ah);
  _br_store4(sp+12, al);
  _br_store4(sp, nah);
  _br_store4(sp+4, nal);
}

static void copy_step(br_word_t sp, br_word_t hp, br_word_t i) {
  br_word_t h, l;
  h = _br_load4(hp+(i*8));
  l = _br_load4((hp+(i*8))+4);
  _br_store4(sp+(i*8), h);
  _br_store4((sp+(i*8))+4, l);
}

static void fold_step(br_word_t hp, br_word_t sp, br_word_t i) {
  br_word_t rh, rl;
  rl = add64(_br_load4(hp+(i*8)), _br_load4((hp+(i*8))+4), _br_load4(sp+(i*8)), _br_load4((sp+(i*8))+4), &rh);
  _br_store4(hp+(i*8), rh);
  _br_store4((hp+(i*8))+4, rl);
}

static void compress(br_word_t hp, br_word_t bp, br_word_t wp, br_word_t sp, br_word_t kp) {
  br_word_t t;
  t = (br_word_t)0;
  while ((br_word_t)(t<(br_word_t)16)) {
    blk_step(wp, bp, t);
    t = t+1;
  }
  while ((br_word_t)(t<(br_word_t)80)) {
    sched_step(wp, t);
    t = t+1;
  }
  t = (br_word_t)0;
  while ((br_word_t)(t<(br_word_t)8)) {
    copy_step(sp, hp, t);
    t = t+1;
  }
  t = (br_word_t)0;
  while ((br_word_t)(t<(br_word_t)80)) {
    round_step(sp, wp, kp, t);
    t = t+1;
  }
  t = (br_word_t)0;
  while ((br_word_t)(t<(br_word_t)8)) {
    fold_step(hp, sp, t);
    t = t+1;
  }
}

static void pad_step(br_word_t tmp, br_word_t src, br_word_t t, br_word_t r) {
  if ((br_word_t)(t<r)) {
    _br_store1(tmp+t, _br_load1(src+t));
  } else {
    if ((br_word_t)(t==r)) {
      _br_store1(tmp+t, (br_word_t)128);
    } else {
      _br_store1(tmp+t, (br_word_t)0);
    }
  }
}

static void copy_out(br_word_t out, br_word_t hp, br_word_t t) {
  br_word_t h, l;
  h = _br_load4(hp+(t*8));
  l = _br_load4((hp+(t*8))+4);
  put_be32(out+(t*8), h);
  put_be32((out+(t*8))+4, l);
}

static void sha512(br_word_t msg, br_word_t len, br_word_t out, br_word_t wp, br_word_t sp, br_word_t kp, br_word_t hp, br_word_t tmp) {
  br_word_t n, base, r, tl, nb, t;
  _br_store4(hp, (br_word_t)0x6a09e667);
  _br_store4(hp+4, (br_word_t)0xf3bcc908);
  _br_store4(hp+8, (br_word_t)0xbb67ae85);
  _br_store4(hp+12, (br_word_t)0x84caa73b);
  _br_store4(hp+16, (br_word_t)0x3c6ef372);
  _br_store4(hp+20, (br_word_t)0xfe94f82b);
  _br_store4(hp+24, (br_word_t)0xa54ff53a);
  _br_store4(hp+28, (br_word_t)0x5f1d36f1);
  _br_store4(hp+32, (br_word_t)0x510e527f);
  _br_store4(hp+36, (br_word_t)0xade682d1);
  _br_store4(hp+40, (br_word_t)0x9b05688c);
  _br_store4(hp+44, (br_word_t)0x2b3e6c1f);
  _br_store4(hp+48, (br_word_t)0x1f83d9ab);
  _br_store4(hp+52, (br_word_t)0xfb41bd6b);
  _br_store4(hp+56, (br_word_t)0x5be0cd19);
  _br_store4(hp+60, (br_word_t)0x137e2179);
  n = len>>7;
  r = len&127;
  nb = (br_word_t)1+((br_word_t)((br_word_t)111<r));
  tl = nb<<7;
  t = (br_word_t)0;
  while ((br_word_t)(t<n)) {
    compress(hp, msg+(t<<7), wp, sp, kp);
    t = t+1;
  }
  base = msg+(n<<7);
  t = (br_word_t)0;
  while ((br_word_t)(t<tl)) {
    pad_step(tmp, base, t, r);
    t = t+1;
  }
  put_be32((tmp+tl)-8, len>>29);
  put_be32((tmp+tl)-4, len<<3);
  t = (br_word_t)0;
  while ((br_word_t)(t<nb)) {
    compress(hp, tmp+(t<<7), wp, sp, kp);
    t = t+1;
  }
  t = (br_word_t)0;
  while ((br_word_t)(t<(br_word_t)8)) {
    copy_out(out, hp, t);
    t = t+1;
  }
}
