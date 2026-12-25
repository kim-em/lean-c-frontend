/* Static initialisers that GCC folds by identities (#638): operations
   whose value does not depend on an operand not known (x & 0, x | -1, x %
   1, x && 0, x || 1), between an operand and itself (x - x, x ^ x, x ==
   x), and conditionals whose condition is not known between arms that
   are the same after GCC's folds; the folded values agree with GCC's,
   also in a block-scope static and in the --emit=c output. */
#include <stdio.h>
#include <string.h>
int g = 7, a[4];
unsigned u = 5;
int *pg = &g;
struct S { int x, y; } s = { 3, 4 };
int v[] = { (g & 0) + 1, (g | -1) + 3, g % 1 + 3, (g && 0) + 4, g || 1, g - g + 6, (g ^ g) + 7,
            (g == g) + 7, (g < g) + 9, (pg == pg) + 9, s.x - (&s)->x + 11, (int)(u | -1) + 13,
            a[1] - a[g * 0 + 1] + 13 };
int *x1 = g ? &a[g * 0 + 1] : &a[1];
int *x2 = g ? &a[2] : &a[2] + 0;
const char *x3 = g ? "ab" : "ab";
int *x4 = g ? (u ? &a[3] : &a[3]) : &a[3];
long x5 = g ? (long)&a[g * 0 + 1] : (long)&a[1];
static int pick(void) {
  static int y = (g - g) + (g & 0) + 15;
  return y;
}
int main(void) {
  for (unsigned i = 0; i < sizeof v / sizeof v[0]; i++) printf("%d ", v[i]);
  printf("\n%d %d %d %d %d %d\n", x1 == &a[1], x2 == &a[2], strcmp(x3, "ab") == 0, x4 == &a[3],
         x5 == (long)&a[1], pick());
  return 0;
}
