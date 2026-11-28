/* Jalon 4 : rejoue sur l'image RV32IM (compilateur prouve de bedrock2, proofs/Ed25519J4Size.v) les vecteurs de
   proofs/Ed25519Vectors4.v : decodage des points, multiplication scalaire, reduction modulo l.
   Interpreteur RV32IM repris de tools/field/rv32im.c (mode machine, sans CSR).
   Usage : ge code.txt finfo.txt vecteurs.txt   (fichiers engendres par run-tests.sh) */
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

/* Appelle la fonction d'adresse [entry] (jusqu'a 4 arguments) ; rend a0 ; ninstr = nombre d'instructions executees. */
static uint32_t call(uint32_t entry, uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3) {
  memset(x, 0, sizeof x); x[1] = SENT; x[2] = STACK_TOP; x[10] = a0; x[11] = a1; x[12] = a2; x[13] = a3; pc = entry; ninstr = 0;
  while (pc != SENT) { step(); if (ninstr > 200000000ull) { fprintf(stderr, "boucle\n"); exit(2); } }
  return x[10];
}

static int hexv(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }
static int unhex(const char *s, uint8_t *o) { int n = (int)strlen(s) / 2; for (int i = 0; i < n; i++) o[i] = hexv(s[2 * i]) * 16 + hexv(s[2 * i + 1]); return n; }
static int fails = 0, checks = 0;
#define CON 0x20000u
#define PS  0x21000u
#define PR  0x22000u
#define PP  0x23000u
#define PT  0x24000u
#define OUT 0x25000u
#define IN  0x26000u
static uint32_t e_from, e_to, e_dec, e_cache, e_smul, e_red;
static uint64_t mx_dec, mx_smul, mx_red64, mx_red32;
static void check(const char *what, const uint8_t *got, const char *exp_hex, const char *ctx) {
  uint8_t e[64]; int n = unhex(exp_hex, e); checks++;
  if (memcmp(got, e, n)) { fails++; if (fails < 20) fprintf(stderr, "ECHEC %s  %s\n", what, ctx); }
}
static void felem_of_hex(uint32_t dst, const char *h) { unhex(h, mem + IN); call(e_from, dst, IN, 0, 0); }
static void bytes_of_felem(uint32_t src, uint8_t *o) { call(e_to, OUT, src, 0, 0); memcpy(o, mem + OUT, 32); }

int main(int argc, char **argv) {
  if (argc < 4) return 2;
  FILE *f = fopen(argv[1], "r"); if (!f) return 2;
  { unsigned w; uint32_t a = 0; while (fscanf(f, "%u", &w) == 1) { memcpy(mem + a, &w, 4); a += 4; } fclose(f); }
  f = fopen(argv[2], "r"); if (!f) return 2;
  { char nm[64]; unsigned off;
    while (fscanf(f, "%63s %u", nm, &off) == 2) {
      if (!strcmp(nm, "fe25519_from_bytes")) e_from = off; else if (!strcmp(nm, "fe25519_to_bytes")) e_to = off;
      else if (!strcmp(nm, "ge_decode")) e_dec = off; else if (!strcmp(nm, "ge_cache")) e_cache = off;
      else if (!strcmp(nm, "ge_smul")) e_smul = off; else if (!strcmp(nm, "sc_reduce")) e_red = off; }
    fclose(f); }
  if (!e_from || !e_to || !e_dec || !e_cache || !e_smul || !e_red) { fprintf(stderr, "table incomplete\n"); return 2; }
  f = fopen(argv[3], "r"); if (!f) return 2;
  char line[4096]; int nd = 0, nm_ = 0, nr = 0;
  while (fgets(line, sizeof line, f)) {
    char *t[16]; int k = 0; for (char *p = strtok(line, " \n"); p && k < 16; p = strtok(NULL, " \n")) t[k++] = p;
    if (k == 0) continue;
    uint8_t g[64];
    if (!strcmp(t[0], "C")) { felem_of_hex(CON, t[1]); felem_of_hex(CON + 40, t[2]); }
    else if (!strcmp(t[0], "D")) {
      nd++; unhex(t[1], mem + PS);
      uint32_t ok = call(e_dec, PR, PS, CON, PT); if (ninstr > mx_dec) mx_dec = ninstr;
      checks++; if ((int)ok != atoi(t[2])) { fails++; fprintf(stderr, "ECHEC decodage ok=%u attendu %s  %s\n", ok, t[2], t[1]); }
      check("entree conservee", mem + PS, t[1], t[1]);
      if (ok == 1) for (int i = 0; i < 4; i++) { bytes_of_felem(PR + 40 * i, g); check("decodage", g, t[3 + i], t[1]); }
    } else if (!strcmp(t[0], "M")) {
      nm_++; unhex(t[1], mem + PS);
      for (int i = 0; i < 4; i++) felem_of_hex(PP + 40 * i, t[2 + i]);
      call(e_cache, CON, PP + 120, PP + 160, 0);
      call(e_smul, PR, PP, CON, PS); if (ninstr > mx_smul) mx_smul = ninstr;
      for (int i = 0; i < 4; i++) { bytes_of_felem(PR + 40 * i, g); check("smul", g, t[6 + i], t[1]); }
    } else if (!strcmp(t[0], "R")) {
      nr++; int n = unhex(t[1], mem + PS);
      call(e_red, PR, PS, n, 0); if (n == 64 && ninstr > mx_red64) mx_red64 = ninstr; if (n == 32 && ninstr > mx_red32) mx_red32 = ninstr;
      check("sc_reduce", mem + PR, t[2], t[1]);
    }
  }
  fclose(f);
  printf("%d decodages, %d multiplications scalaires, %d reductions : %d controles, %d echecs\n", nd, nm_, nr, checks, fails);
  printf("instructions RV32IM par appel (maximum) : ge_decode %llu, ge_smul %llu, sc_reduce(64) %llu, sc_reduce(32) %llu\n",
         (unsigned long long)mx_dec, (unsigned long long)mx_smul, (unsigned long long)mx_red64, (unsigned long long)mx_red32);
  return fails != 0;
}
