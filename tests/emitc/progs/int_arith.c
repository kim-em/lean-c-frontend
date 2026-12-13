/* Integer arithmetic: promotions, usual arithmetic conversions, wrapping. */
#include <stdio.h>
int main(void) {
  unsigned char a = 250, b = 10;
  signed char sc = -100;
  short s = 30000;
  unsigned u = 4000000000u;
  long l = -5;
  unsigned long ul = 7;
  long long ll = 1LL << 40;
  printf("%d %d %d\n", a + b, (unsigned char)(a + b), sc * 2);
  printf("%d %u %ld\n", s * 2, u + 500000000u, l * (long)ul);
  printf("%d %d\n", -7 / 2, -7 % 2);
  printf("%lu %d\n", ul + l, u > -1);
  printf("%lld %llx\n", ll / 3, (unsigned long long)ll * 5);
  printf("%d %d %d\n", 1 << 30, (int)(~0u >> 1), -1 >> 1);
  printf("%d %d %d %d\n", 6 & 3, 6 | 3, 6 ^ 3, !6);
  int x = 10;
  x += 5; x -= 2; x *= 3; x /= 2; x %= 7; x <<= 3; x >>= 1; x &= 0xff; x |= 0x100; x ^= 3;
  printf("%d\n", x);
  unsigned char c = 255; c++; c += 300;
  printf("%d\n", c);
  short sh = 1; sh <<= 20;
  printf("%d\n", sh);
  return x & 0x7f;
}
