/* Jalon 6a : simule l'etage 0 (boot0, puis ed25519_verify de l'image) sur une image de 64 Kio produite par mkimage.
   Part de l'entree de boot0 (apres boot.s : les CSR ne sont pas modelises), s'arrete sur le `mret` de boot0 (MRET : signature
   acceptee) ou sur la boucle `jal x0, 0` (SPIN : refusee). Controles : en dehors de la zone de travail [0x4000, 0x8000) la
   memoire est inchangee ; le `mret` n'est atteint qu'avec a0 = 1 au retour de verify.
   Usage : boot-sim image.bin boot0_base [flip_addr ...]   (chaque flip_addr : un octet de l'image inverse avant l'execution ;
   adresses en decimal ou 0x...). Code de sortie : 0 = MRET, 1 = SPIN, 2 = erreur. */
#define MEM_SZ (1u << 16)
#include "rv32.h"

static uint8_t snap[MEM_SZ];

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage : boot-sim image.bin boot0_base [flip_addr ...]\n"); return 2; }
  FILE *f = fopen(argv[1], "rb"); if (!f) { perror(argv[1]); return 2; }
  size_t n = fread(mem, 1, MEM_SZ, f); fclose(f);
  if (n != MEM_SZ) { fprintf(stderr, "image de %zu octets (attendu %u)\n", n, MEM_SZ); return 2; }
  uint32_t entry = (uint32_t)strtoul(argv[2], NULL, 0);
  for (int i = 3; i < argc; i++) { uint32_t a = (uint32_t)strtoul(argv[i], NULL, 0); mem[a] ^= 0x01; }
  memcpy(snap, mem, MEM_SZ);
  memset(x, 0, sizeof x); x[1] = 0xDEADBEE0u; pc = entry; ninstr = 0; halt_mret = 0;
  uint64_t limit = 400000000ull;
  int spin = 0;
  while (!halt_mret && !spin) {
    uint32_t before = pc, ins = rd32(pc);
    step();
    if (pc == before && !halt_mret) spin = 1;
    (void)ins;
    if (ninstr > limit) { fprintf(stderr, "boucle (limite)\n"); return 2; }
  }
  int viol = 0;
  for (uint32_t a = 0; a < MEM_SZ; a++) {
    if (a >= 0x4000 && a < 0x8000) continue;
    if (mem[a] != snap[a]) { viol++; if (viol < 4) fprintf(stderr, "ECHEC memoire modifiee en %08x\n", a); }
  }
  if (halt_mret) {
    printf("MRET apres %llu instructions (a0 = %u, pc = %08x)\n", (unsigned long long)ninstr, x[10], pc);
    if (x[10] != 1) { fprintf(stderr, "ECHEC : mret atteint avec a0 = %u\n", x[10]); viol++; }
  } else printf("SPIN apres %llu instructions (a0 = %u, pc = %08x)\n", (unsigned long long)ninstr, x[10], pc);
  if (viol) { fprintf(stderr, "%d violations\n", viol); return 2; }
  return halt_mret ? 0 : 1;
}
