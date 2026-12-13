/* Bit-fields: signed, unsigned, widths, packing, zero width, writes. */
#include <stdio.h>
struct flags { unsigned a : 1, b : 3; signed c : 4; unsigned : 0; unsigned d : 7; int e : 2; };
struct mixed { char tag; unsigned long long big : 40; unsigned short s : 9; _Bool ok : 1; };
static struct flags gf = { 1, 5, -3, 100, 1 };
int main(void) {
  struct flags f = { 1, 7, -8, 127, -2 };
  printf("%u %u %d %u %d %zu\n", f.a, f.b, f.c, f.d, f.e, sizeof f);
  f.b += 3; f.c = 9; f.e = 3; f.d++;
  printf("%u %d %d %u\n", f.b, f.c, f.e, f.d);
  printf("%u %u %d %u %d\n", gf.a, gf.b, gf.c, gf.d, gf.e);
  struct mixed m = { 'x', 0xffffffffffULL, 511, 1 };
  m.big += 2;
  printf("%c %llx %u %d %zu\n", m.tag, (unsigned long long)m.big, m.s, m.ok, sizeof m);
  return f.b + f.d;
}
