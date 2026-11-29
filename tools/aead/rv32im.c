/* Interpreteur RV32IM minimal (meme noyau que tools/field/rv32im.c) : execute l image produite par le compilateur prouve de bedrock2
   (proofs/AeadSize.v) et confronte aead_seal (et, en mode "open", aead_open) aux vecteurs (RFC 8439 2.8.2 et tirages aleatoires, voir tools/aead/vectors.py).
   Usage : rv32im-aead code.txt finfo.txt vecteurs.txt */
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

/* Appelle la fonction d'adresse [entry] (jusqu'a 8 arguments) ; ninstr = nombre d'instructions executees. */
static uint64_t call8(uint32_t entry, uint32_t *args) {
  memset(x, 0, sizeof x); x[1] = SENT; x[2] = STACK_TOP; for (int k = 0; k < 8; k++) x[10 + k] = args[k]; pc = entry; ninstr = 0;
  while (pc != SENT) { step(); if (ninstr > 50000000) { fprintf(stderr, "boucle\n"); exit(2); } }
  return ninstr;
}

static int hexv(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }
/* "-" = chaine vide */
static uint32_t unhex(const char *s, uint8_t *o) { if (s[0] == '-') return 0; uint32_t n = strlen(s) / 2; for (uint32_t i = 0; i < n; i++) o[i] = hexv(s[2 * i]) * 16 + hexv(s[2 * i + 1]); return n; }
#define KEY 0x20000u
#define NON 0x20040u
#define AAD 0x20100u
#define PT  0x24000u
#define OUT 0x28000u
#define WS  0x2C000u
static char line[7][20000];
/* Mode "open" : aead_open(out, key, nonce, aad, alen, ct, len, ws) ; le tag est a ct+len. Ligne : cle nonce aad chiffre tag clair ok. */
static int run_open(char **argv) {
  FILE *f = fopen(argv[2], "r"); char nm[64]; unsigned off, entry = 0;
  while (fscanf(f, "%63s %u", nm, &off) == 2) if (!strcmp(nm, "aead_open")) entry = off;
  fclose(f);
  printf("aead_open en %u\n", entry);
  f = fopen(argv[3], "r"); int lines = 0, fails = 0, rej = 0; uint64_t cmax = 0; uint32_t maxlen = 0;
  while (fscanf(f, "%19999s %19999s %19999s %19999s %19999s %19999s %19999s", line[0], line[1], line[2], line[3], line[4], line[5], line[6]) == 7) {
    uint8_t exp_pt[8192];
    unhex(line[0], mem + KEY); unhex(line[1], mem + NON);
    uint32_t alen = unhex(line[2], mem + AAD), len = unhex(line[3], mem + PT);
    unhex(line[4], mem + PT + len);
    uint32_t pl = unhex(line[5], exp_pt); int okx = atoi(line[6]);
    if (okx && pl != len) { fprintf(stderr, "vecteur incoherent ligne %d\n", lines + 1); return 2; }
    memset(mem + OUT, 0xAA, len + 16); memset(mem + WS, 0x55, 272);
    uint32_t args[8] = { OUT, KEY, NON, AAD, alen, PT, len, WS };
    call8(entry, args); lines++; if (ninstr > cmax) cmax = ninstr; if (len > maxlen) maxlen = len;
    int good = (x[10] == (uint32_t)okx);
    if (okx) good = good && !memcmp(mem + OUT, exp_pt, len);
    else { rej++; for (uint32_t i = 0; i < len; i++) if (mem[OUT + i] != 0xAA) good = 0; }  /* rejet : out inchange */
    if (!good) { fails++; if (fails < 10) fprintf(stderr, "ECHEC ligne %d (alen=%u len=%u ok=%d)\n", lines, alen, len, okx); }
  }
  printf("%d vecteurs open (dont %d rejets, longueur jusqu'a %u), %d echecs\n", lines, rej, maxlen, fails);
  printf("instructions RV32IM par appel : maximum %llu\n", (unsigned long long)cmax);
  return fails != 0;
}
int main(int argc, char **argv) {
  if (argc < 4) return 2;
  if (argc >= 5 && !strcmp(argv[4], "open")) { FILE *g = fopen(argv[1], "r"); if (!g) return 2; uint32_t m = 0, v; while (fscanf(g, "%u", &v) == 1) { memcpy(mem + 4 * m, &v, 4); m++; } fclose(g); return run_open(argv); }
  FILE *f = fopen(argv[1], "r"); if (!f) return 2;
  uint32_t n = 0, w; while (fscanf(f, "%u", &w) == 1) { memcpy(mem + 4 * n, &w, 4); n++; } fclose(f);
  f = fopen(argv[2], "r"); char nm[64]; unsigned off, entry = 0;
  while (fscanf(f, "%63s %u", nm, &off) == 2) if (!strcmp(nm, "aead_seal")) entry = off;
  fclose(f);
  printf("image : %u instructions (%u octets), aead_seal en %u\n", n, 4 * n, entry);
  f = fopen(argv[3], "r"); int lines = 0, fails = 0; uint64_t cmax = 0, ctot = 0; uint32_t maxlen = 0;
  while (fscanf(f, "%19999s %19999s %19999s %19999s %19999s %19999s", line[0], line[1], line[2], line[3], line[4], line[5]) == 6) {
    uint8_t exp_ct[8192], exp_tag[16];
    unhex(line[0], mem + KEY); unhex(line[1], mem + NON);
    uint32_t alen = unhex(line[2], mem + AAD), len = unhex(line[3], mem + PT);
    uint32_t cl = unhex(line[4], exp_ct); unhex(line[5], exp_tag);
    if (cl != len) { fprintf(stderr, "vecteur incoherent ligne %d\n", lines + 1); return 2; }
    memset(mem + OUT, 0xAA, len + 16); memset(mem + WS, 0x55, 256);
    uint32_t args[8] = { OUT, KEY, NON, AAD, alen, PT, len, WS };
    call8(entry, args); lines++; ctot += ninstr; if (ninstr > cmax) cmax = ninstr; if (len > maxlen) maxlen = len;
    if (memcmp(mem + OUT, exp_ct, len) || memcmp(mem + OUT + len, exp_tag, 16)) { fails++; if (fails < 10) fprintf(stderr, "ECHEC ligne %d (alen=%u len=%u)\n", lines, alen, len); }
  }
  printf("%d vecteurs (longueur de message jusqu'a %u), %d echecs\n", lines, maxlen, fails);
  printf("instructions RV32IM par appel : maximum %llu, total %llu\n", (unsigned long long)cmax, (unsigned long long)ctot);
  return fails != 0;
}
