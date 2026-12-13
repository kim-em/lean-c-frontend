/* Integer arithmetic at every width and signedness. */
#include <stdio.h>
int main(void) {
  signed char sc = 100; short s = 30000; int i = 2000000000; long l = 9000000000000000000L;
  unsigned char uc = 250; unsigned short us = 65000; unsigned u = 4000000000u; unsigned long ul = 18000000000000000000UL;
  uc += 10; us += 1000; u += 500000000u; ul += 1000000000000000000UL;
  printf("%d %d %u %lu\n", uc, us, u, ul);
  sc = (signed char)(sc + 100); s = (short)(s + 10000);
  printf("%d %d\n", sc, s);
  printf("%d %d %d %d\n", i / 7, i % 7, -i / 7, -i % 7);
  printf("%ld %ld\n", l / 1000, -l % 1000);
  printf("%d %d %d\n", 7 / -2, -7 % 2, -7 / 2);
  unsigned x = 0; x--; printf("%u %x %X %o\n", x, x, 0xabcdefu, 8u);
  long long ll = -1; unsigned long long ull = (unsigned long long)ll;
  printf("%lld %llu\n", ll, ull);
  printf("%d %d %d\n", i >> 3, -i >> 3, 1 << 30);
  printf("%u %u\n", u >> 31, u << 1);
  printf("%d\n", (int)(unsigned char)300);
  printf("%d\n", (int)(signed char)200);
  printf("%d\n", (short)70000);
  printf("%d %d %d\n", 5 & 3, 5 | 3, 5 ^ 3);
  printf("%d %d\n", ~5, -(-5));
  return 0;
}
