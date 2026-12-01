/* Jalon 5 : rejoue sur l'image RV32IM (compilateur prouve de bedrock2, proofs/Ed25519J5Size.v) la fonction ed25519_verify
   sur les vecteurs de tools/ed25519/vecteurs-j5.txt (attendu = Ed25519.verify de la specification Rocq, spec/Ed25519.v,
   extraite en OCaml par tools/ed25519/gen-vecteurs-j5.sh).
   Interpreteur RV32IM repris de tools/ed25519/ge.c (mode machine, sans CSR).
   Usage : verify code.txt finfo.txt vecteurs.txt [stack.txt]   (fichiers engendres par run-tests-j5.sh)
   Controles par vecteur : resultat = attendu (0 ou 1) ; memoire hors zone de travail (pW) et hors pile inchangee (tampon,
   S, constantes compris) ; pile touchee <= pile annoncee par le compilateur (si stack.txt) ou 4 Kio ; bilan des instructions. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MEM_SZ (1u << 20)
#define STACK_TOP 0xF0000u
#define STACK_FILL 0x1000u /* octets de pile surveilles sous STACK_TOP */
#define SENT 0xFFFFFFF0u
static uint8_t mem[MEM_SZ];
static uint32_t x[32], pc;
static uint64_t ninstr;

#define MAXF 128
static char fname[MAXF][48];
static uint32_t foff[MAXF];
static int nf;
static uint64_t fcnt[MAXF];
static int profiling;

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
               if (t) npc = pc + sx(o, 13);
               break; }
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

/* Fonction contenant [a] : dernier debut <= a. */
static int fidx(uint32_t a) {
  int lo = 0, hi = nf - 1;
  while (lo < hi) { int m = (lo + hi + 1) / 2; if (foff[m] <= a) lo = m; else hi = m - 1; }
  return lo;
}

/* Appelle la fonction d'adresse [entry] (jusqu'a 5 arguments) ; rend a0 ; ninstr = nombre d'instructions executees. */
static uint32_t call(uint32_t entry, uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3, uint32_t a4) {
  memset(x, 0, sizeof x); x[1] = SENT; x[2] = STACK_TOP; x[10] = a0; x[11] = a1; x[12] = a2; x[13] = a3; x[14] = a4; pc = entry; ninstr = 0;
  while (pc != SENT) {
    if (profiling) fcnt[fidx(pc)]++;
    step();
    if (ninstr > 400000000ull) { fprintf(stderr, "boucle\n"); exit(2); }
  }
  return x[10];
}

static int hexv(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }
static int unhex(const char *s, uint8_t *o) { int n = (int)strlen(s) / 2; for (int i = 0; i < n; i++) o[i] = hexv(s[2 * i]) * 16 + hexv(s[2 * i + 1]); return n; }

#define PBUF 0x20000u /* R || A || M (au plus 4 Kio) */
#define PS   0x22000u /* S (32 octets) */
#define PC   0x23000u /* constantes : d +0, sqrt(-1) +40, point de base en cache +80 (280 octets) */
#define PW   0x24000u /* zone de travail (3 328 octets) */
#define WSZ  3328u
#define OUT  0x28000u
#define IN   0x29000u
#define GUARD 0x30000u
static uint32_t e_verify, e_from, e_to, e_cache;
static uint8_t snap[MEM_SZ];

static void felem_of_hex(uint32_t dst, const char *h) { unhex(h, mem + IN); call(e_from, dst, IN, 0, 0, 0); }

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage : verify code.txt finfo.txt vecteurs.txt [stack.txt]\n"); return 2; }
  FILE *f = fopen(argv[1], "r"); if (!f) return 2;
  { unsigned w; uint32_t a = 0; while (fscanf(f, "%u", &w) == 1) { memcpy(mem + a, &w, 4); a += 4; } fclose(f); }
  f = fopen(argv[2], "r"); if (!f) return 2;
  { char nm[64]; unsigned off;
    while (fscanf(f, "%63s %u", nm, &off) == 2 && nf < MAXF) {
      strncpy(fname[nf], nm, 47); foff[nf] = off; nf++;
      if (!strcmp(nm, "fe25519_from_bytes")) e_from = off; else if (!strcmp(nm, "fe25519_to_bytes")) e_to = off;
      else if (!strcmp(nm, "ge_cache")) e_cache = off; else if (!strcmp(nm, "ed25519_verify")) e_verify = off; }
    fclose(f); }
  /* tri par adresse */
  for (int i = 0; i < nf; i++) for (int j = i + 1; j < nf; j++) if (foff[j] < foff[i]) {
    uint32_t t = foff[i]; foff[i] = foff[j]; foff[j] = t; char s[48]; memcpy(s, fname[i], 48); memcpy(fname[i], fname[j], 48); memcpy(fname[j], s, 48); }
  if (!e_from || !e_to || !e_cache || !e_verify) { fprintf(stderr, "table incomplete\n"); return 2; }
  uint32_t stack_words = 0;
  if (argc > 4) { FILE *g = fopen(argv[4], "r"); if (g) { unsigned w; if (fscanf(g, "%u", &w) == 1) stack_words = w; fclose(g); } }
  if (!stack_words) stack_words = STACK_FILL / 4;
  f = fopen(argv[3], "r"); if (!f) return 2;
  static char line[16384];
  int nv = 0, nacc = 0, nrej = 0, fails = 0, viol = 0, have_c = 0, have_k = 0;
  uint64_t mx = 0, mn = ~0ull, tot = 0; uint32_t mxstack = 0;
  uint8_t kbytes[640];
  uint64_t prof[MAXF]; int have_prof = 0; uint64_t prof_total = 0;
  while (fgets(line, sizeof line, f)) {
    char *t[96]; int k = 0; for (char *p = strtok(line, " \n"); p && k < 96; p = strtok(NULL, " \n")) t[k++] = p;
    if (k == 0 || t[0][0] == '#') continue;
    if (!strcmp(t[0], "C")) {          /* C d sqrt_m1 BX BY BZ BT */
      felem_of_hex(PC, t[1]); felem_of_hex(PC + 40, t[2]);
      for (int i = 0; i < 4; i++) felem_of_hex(PC + 80 + 40 * i, t[3 + i]);
      call(e_cache, PC, PC + 80 + 120, PC + 80 + 160, 0, 0);  /* K = 2 T d */
      have_c = 1;
    } else if (!strcmp(t[0], "K")) {   /* K h1 ... h80 : 80 constantes de 64 bits (16 chiffres hexa), poids fort d'abord */
      for (int i = 0; i < 80; i++) {
        uint8_t b[8]; unhex(t[1 + i], b);
        uint32_t hi = (uint32_t)b[0] << 24 | (uint32_t)b[1] << 16 | (uint32_t)b[2] << 8 | b[3];
        uint32_t lo = (uint32_t)b[4] << 24 | (uint32_t)b[5] << 16 | (uint32_t)b[6] << 8 | b[7];
        memcpy(kbytes + 8 * i, &hi, 4); memcpy(kbytes + 8 * i + 4, &lo, 4);
      }
      have_k = 1;
    } else if (!strcmp(t[0], "V")) {   /* V attendu pk msg|- sig etiquette */
      if (!have_c || !have_k) { fprintf(stderr, "vecteur avant les lignes C et K\n"); return 2; }
      int expect = atoi(t[1]);
      uint8_t pk[32], sg[64], *m = mem + PBUF + 64; int mlen = strcmp(t[3], "-") ? unhex(t[3], m) : 0;
      unhex(t[2], pk); unhex(t[4], sg);
      memcpy(mem + PBUF, sg, 32); memcpy(mem + PBUF + 32, pk, 32);          /* R || A || M */
      memcpy(mem + PS, sg + 32, 32);
      memset(mem + PW, 0xA5, WSZ); memcpy(mem + PW + 1968, kbytes, 640);   /* travail : contenu quelconque, K recopie */
      memset(mem + STACK_TOP - STACK_FILL, 0xCC, STACK_FILL);
      memcpy(snap, mem, MEM_SZ);
      profiling = !have_prof && expect == 1;
      if (profiling) memset(fcnt, 0, sizeof fcnt);
      uint32_t ok = call(e_verify, PBUF, 64 + mlen, PS, PC, PW);
      nv++;
      if (ninstr > mx) mx = ninstr;
      if (ninstr < mn) mn = ninstr;
      tot += ninstr;
      if (profiling) { memcpy(prof, fcnt, sizeof prof); have_prof = 1; prof_total = ninstr; profiling = 0; }
      if (ok != 0 && ok != 1) { fails++; fprintf(stderr, "ECHEC sortie %u (ni 0 ni 1) : %s\n", ok, t[5]); }
      else if ((int)ok != expect) { fails++; fprintf(stderr, "ECHEC %s : image %u, specification %d\n", t[5], ok, expect); }
      if (expect == 1) nacc++; else nrej++;
      /* memoire inchangee hors zone de travail et hors pile */
      for (uint32_t a = 0; a < MEM_SZ; a++) {
        if (a >= PW && a < PW + WSZ) continue;
        if (a >= STACK_TOP - STACK_FILL && a < STACK_TOP) continue;
        if (mem[a] != snap[a]) { viol++; fprintf(stderr, "ECHEC memoire modifiee en %08x (%s)\n", a, t[5]); break; }
      }
      /* pile : plus bas octet touche */
      uint32_t lowest = STACK_TOP;
      for (uint32_t a = STACK_TOP - STACK_FILL; a < STACK_TOP; a++) if (mem[a] != 0xCC) { lowest = a; break; }
      uint32_t words = (STACK_TOP - lowest + 3) / 4; if (words > mxstack) mxstack = words;
      if (words > stack_words) { viol++; fprintf(stderr, "ECHEC pile %u mots > %u (%s)\n", words, stack_words, t[5]); }
    }
  }
  fclose(f);
  printf("%d vecteurs (%d acceptes, %d refuses par la specification) : %d ecarts de resultat, %d violations memoire/pile\n", nv, nacc, nrej, fails, viol);
  printf("instructions RV32IM par ed25519_verify : minimum %llu, maximum %llu, moyenne %llu ; pile touchee (maximum) %u mots (annoncee %u)\n",
         (unsigned long long)mn, (unsigned long long)mx, (unsigned long long)(nv ? tot / nv : 0), mxstack, stack_words);
  if (have_prof) {
    printf("repartition des instructions (premier vecteur accepte, %llu au total, fonctions > 0,5 %%) :\n", (unsigned long long)prof_total);
    for (int i = 0; i < nf; i++) if (prof[i] * 200 > prof_total)
      printf("  %-20s %10llu  %5.1f %%\n", fname[i], (unsigned long long)prof[i], 100.0 * prof[i] / prof_total);
  }
  return fails != 0 || viol != 0 || nv == 0;
}
