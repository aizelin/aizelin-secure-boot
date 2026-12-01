/* Jalon 6a : assemblage et signature de l'image de demarrage securise (RAM de 64 Kio, plan de proofs/BootPlan.v).
   Sous-commandes :
     mkimage kernel  KImageWords.v kernel.bin
        extrait `img_words` (mots 32 bits petit-boutistes depuis l'adresse 0) de proofs/kernel/KImageWords.v (depot RISC-V) ;
     mkimage msg     kernel.bin boot-segs.out msg.bin
        message M a signer : table (n, puis (debut, longueur) par segment, mots 32 bits LE) puis octets des segments ;
     mkimage img     kernel.bin boot-segs.out ed25519-j5-code.out ed25519-j5-finfo.out boot0-words.out boot0-addrs.out
                     vecteurs-j5.txt sig.bin pub.bin image.bin
        image de 64 Kio : noyau (`mret` de boot.s en 0x58 remplace par `jal x0, boot0`), code de verify en 0x8000, constantes Cst
        (calculees par l'image elle-meme : fe25519_from_bytes puis ge_cache, comme tools/ed25519/verify.c) et K, identifiants
        R || A || S, table des segments, boot0.
   Les fichiers *.out sont les sorties (Redirect) de proofs/BootPlan.v, Boot0.v et Ed25519J5Size.v. Cle de test seulement :
   la signature (sig.bin = R || S, 64 octets) vient de `openssl pkeyutl -sign -rawin` (scripts/boot-image.sh). */
#define MEM_SZ (1u << 20)
#include "rv32.h"

#define IMG_SZ 65536u
static uint8_t img[IMG_SZ], kern[IMG_SZ];
static uint32_t segs[64][2]; static int nsegs;

static uint8_t *slurp(const char *path, size_t *len) {
  FILE *f = fopen(path, "rb"); if (!f) { perror(path); exit(2); }
  fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
  uint8_t *b = malloc((size_t)n + 1); if (fread(b, 1, (size_t)n, f) != (size_t)n) { perror(path); exit(2); }
  fclose(f); b[n] = 0; *len = (size_t)n; return b;
}
/* Tous les entiers decimaux d'un fichier texte (sorties de Rocq) ; les lettres et chaines sont ignorees. */
static long long *ints(const char *path, size_t *cnt) {
  size_t n; uint8_t *b = slurp(path, &n); long long *v = malloc(sizeof(long long) * (n / 2 + 1)); size_t k = 0;
  for (size_t i = 0; i < n;) {
    if (b[i] >= '0' && b[i] <= '9' && (i == 0 || !((b[i - 1] >= 'a' && b[i - 1] <= 'z') || (b[i - 1] >= 'A' && b[i - 1] <= 'Z') || b[i - 1] == '_'))) {
      long long a = 0; while (i < n && b[i] >= '0' && b[i] <= '9') a = a * 10 + (b[i++] - '0'); v[k++] = a;
    } else i++;
  }
  free(b); *cnt = k; return v;
}
static void le32(uint8_t *p, uint32_t v) { p[0] = v; p[1] = v >> 8; p[2] = v >> 16; p[3] = v >> 24; }
static uint32_t rle32(const uint8_t *p) { return p[0] | p[1] << 8 | p[2] << 16 | (uint32_t)p[3] << 24; }

static void load_segs(const char *path) {
  size_t k; long long *v = ints(path, &k);
  if (k % 2 || k / 2 > 64) { fprintf(stderr, "%s : segments illisibles\n", path); exit(2); }
  nsegs = (int)(k / 2);
  for (int i = 0; i < nsegs; i++) { segs[i][0] = (uint32_t)v[2 * i]; segs[i][1] = (uint32_t)v[2 * i + 1]; }
  free(v);
}
/* table puis octets ; rend la longueur de M */
static size_t build_msg(uint8_t *out) {
  size_t o = 0; le32(out + o, (uint32_t)nsegs); o += 4;
  for (int i = 0; i < nsegs; i++) { le32(out + o, segs[i][0]); le32(out + o + 4, segs[i][1] - segs[i][0]); o += 8; }
  for (int i = 0; i < nsegs; i++) { memcpy(out + o, kern + segs[i][0], segs[i][1] - segs[i][0]); o += segs[i][1] - segs[i][0]; }
  return o;
}
static void load_kernel(const char *path) {
  size_t n; uint8_t *b = slurp(path, &n); if (n > IMG_SZ) { fprintf(stderr, "noyau trop grand\n"); exit(2); }
  memset(kern, 0, sizeof kern); memcpy(kern, b, n); free(b);
}
static int hexv(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }
static int unhex(const char *s, uint8_t *o) { int n = (int)strlen(s) / 2; for (int i = 0; i < n; i++) o[i] = hexv(s[2 * i]) * 16 + hexv(s[2 * i + 1]); return n; }
static void put(const char *path, const uint8_t *b, size_t n) {
  FILE *f = fopen(path, "wb"); if (!f) { perror(path); exit(2); } fwrite(b, 1, n, f); fclose(f);
}
static uint32_t enc_jal(uint32_t rd, int32_t off) {
  uint32_t o = (uint32_t)off;
  return ((o >> 20 & 1) << 31) | ((o >> 1 & 0x3ff) << 21) | ((o >> 11 & 1) << 20) | ((o >> 12 & 0xff) << 12) | (rd << 7) | 0x6f;
}

int main(int argc, char **argv) {
  if (argc >= 4 && !strcmp(argv[1], "kernel")) {
    size_t n; uint8_t *b = slurp(argv[2], &n); char *p = strstr((char *)b, "img_words"); if (!p) { fprintf(stderr, "img_words introuvable\n"); return 2; }
    p = strchr(p, '['); size_t w = 0; uint8_t *o = calloc(IMG_SZ, 1);
    for (; p && *p && *p != ']'; p++) if (p[0] == '0' && p[1] == 'x') { if (w * 4 >= IMG_SZ) { fprintf(stderr, "trop de mots\n"); return 2; } le32(o + 4 * w++, (uint32_t)strtoul(p + 2, &p, 16)); p--; }
    put(argv[3], o, w * 4); printf("noyau : %zu mots (%zu octets)\n", w, w * 4); return 0;
  }
  if (argc >= 5 && !strcmp(argv[1], "msg")) {
    load_kernel(argv[2]); load_segs(argv[3]); static uint8_t m[IMG_SZ]; size_t n = build_msg(m); put(argv[4], m, n);
    printf("message : %zu octets (%d segments)\n", n, nsegs); return 0;
  }
  if (argc >= 11 && !strcmp(argv[1], "img")) {
    load_kernel(argv[2]); load_segs(argv[3]);
    size_t k; long long *code = ints(argv[4], &k); size_t ncode = k;
    size_t fl; uint8_t *fi = slurp(argv[5], &fl); uint32_t e_from = 0, e_cache = 0, e_verify = 0;
    for (size_t i = 0; i + 1 < fl; i++) if (fi[i] == '"') { /* ("nom", offset) */
      size_t j = i + 1; while (j < fl && fi[j] != '"') j++;
      char nm[64] = {0}; memcpy(nm, fi + i + 1, j - i - 1 < 63 ? j - i - 1 : 63);
      size_t q = j + 1; while (q < fl && (fi[q] < '0' || fi[q] > '9')) q++;
      uint32_t off = 0; while (q < fl && fi[q] >= '0' && fi[q] <= '9') off = off * 10 + (fi[q++] - '0');
      if (!strcmp(nm, "fe25519_from_bytes")) e_from = off + 1; else if (!strcmp(nm, "ge_cache")) e_cache = off + 1; else if (!strcmp(nm, "ed25519_verify")) e_verify = off + 1;
      i = q;
    }
    if (!e_from || !e_cache || !e_verify) { fprintf(stderr, "finfo incomplet\n"); return 2; }
    e_from--; e_cache--; e_verify--;
    size_t nb; long long *b0 = ints(argv[6], &nb);
    size_t na; long long *ad = ints(argv[7], &na); if (na < 9) { fprintf(stderr, "adresses incompletes\n"); return 2; }
    uint32_t boot0_base = ad[0], verify_entry = ad[1], kc = ad[2], cred = ad[3], tab = ad[4], cst = ad[5];
    if (verify_entry != 0x8000u + e_verify) { fprintf(stderr, "ECHEC : entree de verify %u != 0x8000 + %u\n", verify_entry, e_verify); return 2; }
    /* noyau */
    memcpy(img, kern, 0x8000u);
    if (rle32(img + 0x58) != 0x30200073u) { fprintf(stderr, "ECHEC : le mot 0x58 du noyau n'est pas `mret`\n"); return 2; }
    le32(img + 0x58, enc_jal(0, (int32_t)boot0_base - 0x58));
    for (uint32_t a = 0x4000; a < 0x8000; a++) if (img[a]) { fprintf(stderr, "ECHEC : noyau non nul en %04x\n", a); return 2; }
    /* code de verify (code.out : mots decimaux), en 0x8000 */
    if (0x8000u + 4 * ncode > cst) { fprintf(stderr, "ECHEC : code de verify trop long\n"); return 2; }
    for (size_t i = 0; i < ncode; i++) le32(img + 0x8000 + 4 * i, (uint32_t)code[i]);
    /* constantes : calculees par l'image (zone de travail de l'emulateur : code en 0x8000, entrees en 0x29000) */
    memcpy(mem + 0x8000, img + 0x8000, 4 * ncode);
    { static char line[16384]; FILE *f = fopen(argv[8], "r"); if (!f) { perror(argv[8]); return 2; }
      uint8_t kb[640]; int have_c = 0, have_k = 0; const uint32_t PC = 0x23000, IN = 0x29000, SPT = 0xF0000;
      while (fgets(line, sizeof line, f)) {
        char *t[96]; int c = 0; for (char *p = strtok(line, " \n"); p && c < 96; p = strtok(NULL, " \n")) t[c++] = p;
        if (c == 0 || t[0][0] == '#') continue;
        if (!strcmp(t[0], "C") && !have_c) {
          for (int i = 0; i < 6; i++) { unhex(t[1 + i], mem + IN); call(0x8000u + e_from, SPT, i == 0 ? PC : i == 1 ? PC + 40 : PC + 80 + 40 * (i - 2), IN, 0, 0, 0); }
          call(0x8000u + e_cache, SPT, PC, PC + 80 + 120, PC + 80 + 160, 0, 0); have_c = 1;
        } else if (!strcmp(t[0], "K") && !have_k) {
          for (int i = 0; i < 80; i++) { uint8_t bb[8]; unhex(t[1 + i], bb);
            le32(kb + 8 * i, (uint32_t)bb[0] << 24 | bb[1] << 16 | bb[2] << 8 | bb[3]); le32(kb + 8 * i + 4, (uint32_t)bb[4] << 24 | bb[5] << 16 | bb[6] << 8 | bb[7]); }
          have_k = 1;
        }
        if (have_c && have_k) break;
      }
      fclose(f); if (!have_c || !have_k) { fprintf(stderr, "lignes C et K absentes de %s\n", argv[8]); return 2; }
      memcpy(img + cst, mem + PC, 280); memcpy(img + kc, kb, 640); }
    /* identifiants R || A || S */
    { size_t sl, pl; uint8_t *sg = slurp(argv[9], &sl), *pk = slurp(argv[10], &pl);
      if (sl != 64 || pl != 32) { fprintf(stderr, "ECHEC : signature de %zu octets, cle de %zu octets\n", sl, pl); return 2; }
      memcpy(img + cred, sg, 32); memcpy(img + cred + 32, pk, 32); memcpy(img + cred + 64, sg + 32, 32); }
    /* table des segments */
    { le32(img + tab, (uint32_t)nsegs); for (int i = 0; i < nsegs; i++) { le32(img + tab + 4 + 8 * i, segs[i][0]); le32(img + tab + 8 + 8 * i, segs[i][1] - segs[i][0]); } }
    /* boot0 */
    for (size_t i = 0; i < nb; i++) le32(img + boot0_base + 4 * i, (uint32_t)b0[i]);
    if (boot0_base + 4 * nb > IMG_SZ) { fprintf(stderr, "ECHEC : boot0 deborde de la RAM\n"); return 2; }
    put(argv[argc - 1], img, IMG_SZ);
    printf("image : %u octets ; boot0 %zu mots en %04x ; verify en %04x (%zu mots) ; Cst %04x, K %04x, R||A||S %04x, table %04x (%d segments)\n",
           IMG_SZ, nb, boot0_base, 0x8000u, ncode, cst, kc, cred, tab, nsegs);
    return 0;
  }
  fprintf(stderr, "usage : voir l'en-tete de mkimage.c\n"); return 2;
}
