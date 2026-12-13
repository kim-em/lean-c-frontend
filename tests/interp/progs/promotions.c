/* Integer promotions of small types and unsigned wraparound. */
#include <stdio.h>
int main(void) {
  unsigned char a = 200, b = 100;
  int s = a + b; unsigned char t = a + b;
  printf("%d %d\n", s, t);
  signed char c = -100, d = -100; int e = c + d; signed char f = (signed char)(c + d);
  printf("%d %d\n", e, f);
  unsigned short us = 0; us--; printf("%d\n", us);
  unsigned short m = 50000; printf("%d\n", m * 2 > 65535);
  unsigned u = 1; printf("%u %u\n", u - 2, -u);
  unsigned long long big = 0xFFFFFFFFFFFFFFFFull; big += 2; printf("%llu\n", big);
  char x = 'a'; printf("%zu %zu\n", sizeof x, sizeof(x + 0));
  unsigned char sh = 0x80; printf("%d\n", sh << 1);
  printf("%d\n", (unsigned char)~(unsigned char)0x0f);
  int i = -1; printf("%u %lu\n", (unsigned)i, (unsigned long)i);
  return t;
}
