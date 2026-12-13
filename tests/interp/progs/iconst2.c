/* More integer constant expressions: casts, unsigned wraparound, shifts. */
#include <stdio.h>
#include <stddef.h>
struct s { char a; int b; double c; };
int main(void) {
  unsigned w = 0u - 1u;
  unsigned short us = (unsigned short)(65535 + 2);
  signed char sc = (signed char)(127 + 1);
  long long mn = (-9223372036854775807LL - 1) / 2 + 0 * 0;
  unsigned long long wrap = 18446744073709551615ULL + 2;
  int divs = -7 / 2 * 2 + -7 % 2;
  int prec = 1 + 2 * 3 << 1 & 0xff | 0x100 ^ 0x3;
  int off = (int)offsetof(struct s, c) + (int)offsetof(struct s, b);
  int nested = ((((1 + 2) * 3 - 4) / 5) % 6) << 7;
  unsigned long hi = 1UL << 63 >> 63;
  int cmp = (-1 < 0u) + (-1L < 0u) * 2;
  int lnot = !0 + !5 + !!7;
  int bits = ~(~0u << 5);
  long mix = 'x' * 2L - 'y';
  printf("%u %d %d %lld %llu %d %d %d %d %lu %d %d %d %ld\n", w, us, sc, mn, wrap, divs, prec, off, nested, hi, cmp, lnot, bits, mix);
  switch (5) { case 2 + 3: puts("case folded"); break; default: puts("no"); }
  int arr[(3 + 4) * 2]; printf("%zu\n", sizeof arr / sizeof *arr);
  return (0x7f & 0x3c) >> 2;
}
