/* Banc d'essai SHA-512 : le C engendré par le back-end ToCString de bedrock2 (sha512.gen.c) tourne en RV32IM sous QEMU
   sur des messages pseudo-aléatoires de longueurs 0..300, puis 1000, 4096 et un million de 'a' (FIPS 180-4).
   Chaque ligne imprimée : "<longueur> <condensat en hexadécimal>". */
#include "sha512.gen.c"
#include "ktab.h"

#define UART (*(volatile uint8_t *)0x10000000)
static void putc_(char c) { UART = (uint8_t)c; }
static void print_hex(const uint8_t *p, int n) {
  static const char *d = "0123456789abcdef";
  for (int i = 0; i < n; i++) { putc_(d[p[i] >> 4]); putc_(d[p[i] & 15]); }
}
static void print_dec(uint32_t v) {
  char b[12]; int i = 0;
  if (v == 0) { putc_('0'); return; }
  while (v) { b[i++] = '0' + (v % 10); v /= 10; }
  while (i) putc_(b[--i]);
}

static uint8_t msg[1000008];
static uint32_t wbuf[160] __attribute__((aligned(16)));
static uint32_t sbuf[16] __attribute__((aligned(16)));
static uint32_t hbuf[16] __attribute__((aligned(16)));
static uint32_t tmpb[64] __attribute__((aligned(16)));
static uint8_t out[64] __attribute__((aligned(16)));

static void run(uint32_t len) {
  sha512((br_word_t)msg, len, (br_word_t)out, (br_word_t)wbuf, (br_word_t)sbuf, (br_word_t)ktab, (br_word_t)hbuf, (br_word_t)tmpb);
  print_dec(len); putc_(' '); print_hex(out, 64); putc_('\n');
}

int main(void) {
  uint32_t x = 12345;
  for (uint32_t i = 0; i < 4096; i++) { x = x * 1103515245u + 12345u; msg[i] = (uint8_t)(x >> 16); }
  for (uint32_t len = 0; len <= 300; len++) run(len);
  run(1000); run(4096);
  for (uint32_t i = 0; i < 1000000; i++) msg[i] = 'a';
  run(1000000);
  return 0;
}

void *memcpy(void *d, const void *s, unsigned long n) {
  uint8_t *dd = d; const uint8_t *ss = s;
  while (n--) *dd++ = *ss++;
  return d;
}
