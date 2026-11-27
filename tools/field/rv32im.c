/* Interpreteur RV32IM minimal (mode machine, sans CSR) : execute l'image produite par le compilateur prouve de bedrock2
   (proofs/Field25519Size.v) et la confronte aux vecteurs de proofs/Field25519Vectors.v.
   Usage : rv32im code.txt finfo.txt vecteurs.txt   (fichiers engendres par run-tests.sh) */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MEM_SZ (1u << 20)
#define STACK_TOP 0xF0000u
#define SENT 0xFFFFFFF0u
static uint8_t mem[MEM_SZ];
static uint32_t x[32], pc;
static uint64_t ninstr;

static uint32_t rd32(uint32_t a) {
  if (a + 4 > MEM_SZ) { fprintf(stderr, "lecture hors memoire %08x pc=%08x\n", a, pc); exit(2); }
  uint32_t v; memcpy(&v, mem + a, 4); return v;
}
static int32_t sx(uint32_t v, int bits) { return (int32_t)(v << (32 - bits)) >> (32 - bits); }

static void step(void) {
  uint32_t i = rd32(pc), op = i & 0x7f, rd = (i >> 7) & 31, f3 = (i >> 12) & 7, rs1 = (i >> 15) & 31, rs2 = (i >> 20) & 31, f7 = i >> 25;
  uint32_t a = x[rs1], b = x[rs2], npc = pc + 4, r = 0; int wr = 0;
  int32_t immI = (int32_t)i >> 20;
  switch (op) {
  case 0x37: r = i & 0xfffff000; wr = 1; break;
  case 0x17: r = pc + (i & 0xfffff000); wr = 1; break;
  case 0x6f: { uint32_t o = (((i >> 31) & 1) << 20) | (((i >> 12) & 0xff) << 12) | (((i >> 20) & 1) << 11) | (((i >> 21) & 0x3ff) << 1);
               r = pc + 4; wr = 1; npc = pc + sx(o, 21); break; }
  case 0x67: r = pc + 4; wr = 1; npc = (a + immI) & ~1u; break;
  case 0x63: { uint32_t o = (((i >> 31) & 1) << 12) | (((i >> 7) & 1) << 11) | (((i >> 25) & 0x3f) << 5) | (((i >> 8) & 0xf) << 1);
               int t = 0;
               switch (f3) { case 0: t = a == b; break; case 1: t = a != b; break; case 4: t = (int32_t)a < (int32_t)b; break;
                 case 5: t = (int32_t)a >= (int32_t)b; break; case 6: t = a < b; break; case 7: t = a >= b; break;
                 default: fprintf(stderr, "branche inconnue %08x\n", i); exit(2); }
               if (t) npc = pc + sx(o, 13); break; }
  case 0x03: { uint32_t ad = a + immI;
               if (ad + 4 > MEM_SZ) { fprintf(stderr, "lecture hors memoire %08x pc=%08x\n", ad, pc); exit(2); }
               if (f3 == 2) r = rd32(ad);
               else if (f3 == 0) r = sx(mem[ad], 8); else if (f3 == 4) r = mem[ad];
               else if (f3 == 1) { uint16_t h; memcpy(&h, mem + ad, 2); r = sx(h, 16); }
               else if (f3 == 5) { uint16_t h; memcpy(&h, mem + ad, 2); r = h; }
               else { fprintf(stderr, "load inconnu %08x\n", i); exit(2); }
               wr = 1; break; }
  case 0x23: { uint32_t o = ((i >> 25) << 5) | ((i >> 7) & 31); uint32_t ad = a + sx(o, 12);
               if (ad + 4 > MEM_SZ) { fprintf(stderr, "ecriture hors memoire %08x pc=%08x\n", ad, pc); exit(2); }
               if (f3 == 2) memcpy(mem + ad, &b, 4); else if (f3 == 0) mem[ad] = b;
               else if (f3 == 1) { uint16_t h = b; memcpy(mem + ad, &h, 2); }
               else { fprintf(stderr, "store inconnu %08x\n", i); exit(2); } break; }
  case 0x13: { uint32_t sh = rs2; wr = 1;
               switch (f3) { case 0: r = a + immI; break; case 2: r = (int32_t)a < immI; break; case 3: r = a < (uint32_t)immI; break;
                 case 4: r = a ^ immI; break; case 6: r = a | immI; break; case 7: r = a & immI; break;
                 case 1: r = a << sh; break; case 5: r = (f7 & 0x20) ? (uint32_t)((int32_t)a >> sh) : a >> sh; break; } break; }
  case 0x33: wr = 1;
    if (f7 == 1) { switch (f3) {
        case 0: r = a * b; break;
        case 1: r = (uint32_t)(((int64_t)(int32_t)a * (int64_t)(int32_t)b) >> 32); break;
        case 2: r = (uint32_t)(((int64_t)(int32_t)a * (int64_t)(uint64_t)b) >> 32); break;
        case 3: r = (uint32_t)(((uint64_t)a * (uint64_t)b) >> 32); break;
        case 4: r = b == 0 ? 0xffffffffu : ((int32_t)a == INT32_MIN && (int32_t)b == -1) ? a : (uint32_t)((int32_t)a / (int32_t)b); break;
        case 5: r = b == 0 ? 0xffffffffu : a / b; break;
        case 6: r = b == 0 ? a : ((int32_t)a == INT32_MIN && (int32_t)b == -1) ? 0 : (uint32_t)((int32_t)a % (int32_t)b); break;
        case 7: r = b == 0 ? a : a % b; break; } }
    else switch (f3) {
        case 0: r = (f7 & 0x20) ? a - b : a + b; break; case 1: r = a << (b & 31); break; case 2: r = (int32_t)a < (int32_t)b; break;
        case 3: r = a < b; break; case 4: r = a ^ b; break; case 5: r = (f7 & 0x20) ? (uint32_t)((int32_t)a >> (b & 31)) : a >> (b & 31); break;
        case 6: r = a | b; break; case 7: r = a & b; break; }
    break;
  default: fprintf(stderr, "instruction inconnue %08x en %08x\n", i, pc); exit(2);
  }
  if (wr && rd) x[rd] = r;
  x[0] = 0; pc = npc; ninstr++;
}

/* Appelle la fonction d'adresse [entry] (jusqu'a 3 arguments) ; ninstr = nombre d'instructions executees. */
static uint64_t call(uint32_t entry, uint32_t a0, uint32_t a1, uint32_t a2) {
  memset(x, 0, sizeof x); x[1] = SENT; x[2] = STACK_TOP; x[10] = a0; x[11] = a1; x[12] = a2; pc = entry; ninstr = 0;
  while (pc != SENT) { step(); if (ninstr > 50000000) { fprintf(stderr, "boucle\n"); exit(2); } }
  return ninstr;
}

static uint32_t ent_add, ent_sub, ent_mul, ent_sq, ent_cadd, ent_csub, ent_from, ent_to, ent_inv;
static int hexv(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }
static void unhex(const char *s, uint8_t *o) { for (int i = 0; i < 32; i++) o[i] = hexv(s[2 * i]) * 16 + hexv(s[2 * i + 1]); }
static int fails = 0, checks = 0;
static uint64_t cmax_mul, cmax_sq, cmax_inv, cmax_add, cmax_sub, cmax_from, cmax_to;
#define A 0x20000u
#define B 0x20100u
#define R 0x20200u
#define S 0x20300u
#define O 0x20400u
#define IN 0x20500u
static void to_bytes_of(uint32_t felem, uint8_t *out32) { call(ent_to, O, felem, 0); memcpy(out32, mem + O, 32); }
/* sortie « loose » (add, sub) : to_bytes exige des bornes serrees ; mul par 1 (entree loose acceptee) les restaure */
#define ONE 0x20600u
static void tighten_to_bytes(uint32_t felem, uint8_t *out32) { call(ent_mul, felem, felem, ONE); to_bytes_of(felem, out32); }
static void check(const char *what, const uint8_t *got, const char *exp_hex, const char *a, const char *b) {
  uint8_t e[32]; unhex(exp_hex, e); checks++;
  if (memcmp(got, e, 32)) { fails++; if (fails < 10) fprintf(stderr, "ECHEC %s  a=%s b=%s\n", what, a, b); }
}
static uint64_t mx(uint64_t m, uint64_t v) { return v > m ? v : m; }

int main(int argc, char **argv) {
  if (argc < 4) return 2;
  FILE *f = fopen(argv[1], "r"); if (!f) return 2;
  uint32_t n = 0, w; while (fscanf(f, "%u", &w) == 1) { memcpy(mem + 4 * n, &w, 4); n++; } fclose(f);
  f = fopen(argv[2], "r"); char nm[64]; unsigned off;
  while (fscanf(f, "%63s %u", nm, &off) == 2) {
    if (!strcmp(nm, "fe25519_add")) ent_add = off; else if (!strcmp(nm, "fe25519_sub")) ent_sub = off;
    else if (!strcmp(nm, "fe25519_mul")) ent_mul = off; else if (!strcmp(nm, "fe25519_square")) ent_sq = off;
    else if (!strcmp(nm, "fe25519_carry_add")) ent_cadd = off; else if (!strcmp(nm, "fe25519_carry_sub")) ent_csub = off;
    else if (!strcmp(nm, "fe25519_from_bytes")) ent_from = off; else if (!strcmp(nm, "fe25519_to_bytes")) ent_to = off;
    else if (!strcmp(nm, "fe25519_inv")) ent_inv = off; }
  fclose(f);
  printf("image : %u instructions (%u octets)\n", n, 4 * n);
  { uint8_t one[32] = {1}; memcpy(mem + IN, one, 32); call(ent_from, ONE, IN, 0); }
  f = fopen(argv[3], "r"); char l[7][80]; uint8_t g[32]; int lines = 0;
  while (fscanf(f, "%79s %79s %79s %79s %79s %79s %79s", l[0], l[1], l[2], l[3], l[4], l[5], l[6]) == 7) {
    lines++;
    unhex(l[0], mem + IN); call(ent_from, A, IN, 0); cmax_from = mx(cmax_from, ninstr);
    unhex(l[1], mem + IN); call(ent_from, B, IN, 0);
    call(ent_add, R, A, B);  cmax_add = mx(cmax_add, ninstr); tighten_to_bytes(R, g); check("add", g, l[2], l[0], l[1]);
    call(ent_cadd, R, A, B); to_bytes_of(R, g); cmax_to = mx(cmax_to, ninstr); check("carry_add", g, l[2], l[0], l[1]);
    call(ent_sub, R, A, B);  cmax_sub = mx(cmax_sub, ninstr); tighten_to_bytes(R, g); check("sub", g, l[3], l[0], l[1]);
    call(ent_csub, R, A, B); to_bytes_of(R, g); check("carry_sub", g, l[3], l[0], l[1]);
    call(ent_mul, R, A, B);  cmax_mul = mx(cmax_mul, ninstr); to_bytes_of(R, g); check("mul", g, l[4], l[0], l[1]);
    call(ent_sq, R, A, 0);   cmax_sq = mx(cmax_sq, ninstr); to_bytes_of(R, g); check("square", g, l[5], l[0], l[1]);
    call(ent_inv, R, A, 0);  cmax_inv = mx(cmax_inv, ninstr); to_bytes_of(R, g); check("inv", g, l[6], l[0], l[1]);
    /* (a+b)(a-b) = a^2 - b^2 : add et sub produisent des elements loose, que mul accepte */
    call(ent_add, R, A, B); call(ent_sub, S, A, B); call(ent_mul, R, R, S); to_bytes_of(R, g);
    { uint8_t t1[32]; call(ent_sq, S, A, 0); call(ent_sq, R, B, 0); call(ent_sub, R, S, R); tighten_to_bytes(R, t1); checks++;
      if (memcmp(g, t1, 32)) { fails++; if (fails < 10) fprintf(stderr, "ECHEC (a+b)(a-b)  a=%s b=%s\n", l[0], l[1]); } }
  }
  printf("%d lignes de vecteurs, %d controles, %d echecs\n", lines, checks, fails);
  printf("instructions RV32IM par appel (maximum) : from_bytes %llu, to_bytes %llu, add %llu, sub %llu, mul %llu, square %llu, inv %llu\n",
         (unsigned long long)cmax_from, (unsigned long long)cmax_to, (unsigned long long)cmax_add, (unsigned long long)cmax_sub,
         (unsigned long long)cmax_mul, (unsigned long long)cmax_sq, (unsigned long long)cmax_inv);
  return fails != 0;
}
