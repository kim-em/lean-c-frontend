/* Static initialisers that GCC folds algebraically (#631): a product with
   a factor 0, addresses in integers narrower or wider than a pointer that
   cancel out, and conditionals between arms of the same value whose
   condition is not known; the folded values agree with GCC's, also in a
   block-scope static and in the --emit=c output. */
#include <stdio.h>
int g = 7, a[4];
int *pg = &g;
extern int w __attribute__((weak));
__extension__ typedef __int128 I128;
int v[] = { g * 0 + 1, a[2] * 0 + 2, (int)(long)&g * 0 + 3, (unsigned)&g + 4 - (unsigned)&g,
            (char)&g + 5 - (char)&g, (unsigned)((long)&g + 6) - (unsigned)(long)&g,
            (int)((I128)(long)&g + 7 - (long)&g), (long)&g + 4 ? 8 : 8, &w ? 9 : 9,
            g ? 10 : 10L, pg ? 11 : 11, (int)(long)&g == (int)(long)&g };
long x1 = (long)((I128)(long)&g + 4);
long x2 = &w ? (long)&a[1] + 4 : 4 + (long)&a[1];
int *x3 = (int *)(long)(I128)(long)&a[2];
int *x5 = g ? &a[1] : &a[1];
struct T { long m; int bf : 4; } x4 = { g ? 3 : 3, (g >> 1) * 0 + 5 };
static int pick(void) {
  static int y = (g & 1) * 0 + (&w ? 12 : 12);
  return y;
}
int main(void) {
  for (unsigned i = 0; i < sizeof v / sizeof v[0]; i++) printf("%d ", v[i]);
  printf("\n%d %d %d %ld %d %d %d\n", x1 == (long)&g + 4, x2 == (long)&a[2], x3 == &a[2], x4.m,
         x4.bf, pick(), x5 == &a[1]);
  return 0;
}
