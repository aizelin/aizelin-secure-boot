/* Interpreteur RV32IM minimal (mode machine, sans CSR) repris de tools/ed25519/verify.c (lui, auipc, jal, jalr, branches,
   chargements/rangements, op-imm, op, M ; `mret` (0x30200073) arrete la machine : halt_mret = 1).
   Usage : definir MEM_SZ avant d'inclure ce fichier. */
#ifndef RV32_H
#define RV32_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef MEM_SZ
#define MEM_SZ (1u << 16)
#endif
#define SENT 0xFFFFFFF0u
static uint8_t mem[MEM_SZ];
static uint32_t x[32], pc;
static uint64_t ninstr;
static int halt_mret;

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
  case 0x73: if (i == 0x30200073u) { halt_mret = 1; npc = pc; break; } fprintf(stderr, "SYSTEM inconnue %08x en %08x\n", i, pc); exit(2);
  default: fprintf(stderr, "instruction inconnue %08x en %08x\n", i, pc); exit(2);
  }
  if (wr && rd) x[rd] = r;
  x[0] = 0; pc = npc; ninstr++;
}

/* Appelle la fonction d'adresse [entry] (jusqu'a 5 arguments, pile en [sp_top]) ; rend a0. */
static uint32_t call(uint32_t entry, uint32_t sp_top, uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3, uint32_t a4) {
  memset(x, 0, sizeof x); x[1] = SENT; x[2] = sp_top; x[10] = a0; x[11] = a1; x[12] = a2; x[13] = a3; x[14] = a4; pc = entry; ninstr = 0;
  while (pc != SENT) {
    step();
    if (ninstr > 400000000ull) { fprintf(stderr, "boucle\n"); exit(2); }
  }
  return x[10];
}
#endif
