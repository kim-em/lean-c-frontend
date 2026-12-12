/* Bit-fields: signed, unsigned, packed, read-modify-write. */
#include <stdio.h>
struct bf { unsigned a : 3; int b : 4; unsigned c : 1; unsigned long long d : 40; _Bool e : 1; };
struct __attribute__((packed)) pk { char x; unsigned y : 12; unsigned z : 9; };
int main(void) {
  struct bf s = {5, -3, 1, 0x123456789aULL, 1};
  printf("%u %d %u %llx %d\n", s.a, s.b, s.c, (unsigned long long)s.d, s.e);
  s.a += 4; s.b = 7; s.b++; s.c = 2; 
  printf("%u %d %u\n", s.a, s.b, s.c);
  int v = (s.b = 9); printf("%d %d\n", v, s.b);
  s.d = s.d * 2 + 1; printf("%llx\n", (unsigned long long)s.d);
  struct pk p = {'q', 4095, 300};
  p.y++; p.z -= 1;
  printf("%c %u %u %zu\n", p.x, p.y, p.z, sizeof p);
  struct bf t = s; t.a = 1; printf("%u %u\n", s.a, t.a);
  for (int i = 0; i < 20; i++) s.b = (s.b + 3) & 7;
  printf("%d\n", s.b);
  return s.a;
}
