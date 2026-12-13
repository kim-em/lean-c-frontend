/* Integer conversions and the usual arithmetic conversions. */
#include <stdio.h>
int main(void) {
  int neg = -1; unsigned one = 1;
  printf("%d\n", neg < one);
  printf("%d\n", (long)neg < (long)one);
  unsigned char c = 255; signed char d = -1;
  printf("%d %d %d\n", c == d, c, d);
  unsigned short a = 65535, b = 65535;
  printf("%d\n", (unsigned)a * b > 0);
  printf("%u\n", (unsigned)a * b);
  long l = -5; unsigned long ul = 3;
  printf("%lu\n", l + ul);
  printf("%d\n", (int)3000000000u);
  printf("%lld\n", (long long)(int)-7);
  printf("%llu\n", (unsigned long long)(unsigned)-7);
  printf("%d\n", (_Bool)256 + (_Bool)0 + (_Bool)-3);
  printf("%zu %zu %zu\n", sizeof(char), sizeof(long), sizeof(int *));
  char ch = 'A'; ch += 2; printf("%c%c\n", ch, ch + 1);
  return 3;
}
