/* References through other C names of a symbol (decision 39) in a
   translation unit linked with another: the link must keep them working
   once the other names are gone. */
#include <stdio.h>
int g(void) __asm__("f");
extern long y __asm__("x");
long x = 40;
int f(void) { return 1; }
int k(void);
int main(void) {
  int r = k();
  printf("%ld %d %d\n", y, g(), r);
  return (int)y + g() + r == 84 ? 0 : 1;
}
