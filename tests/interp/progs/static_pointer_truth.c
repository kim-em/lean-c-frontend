/* The truth and comparisons of pointer constants in static initialisers
   (#332, #333): the folded values, nested in arithmetic, in members,
   elements, bit-fields and a block-scope static, agree with GCC's, also
   in the --emit=c output. */
#include <stdio.h>
int g, h, a[2];
struct S { int m, n; } s;
int f(void) { return 0; }
int wd __attribute__((weak)) = 1;
int v[] = { &g == 0, &g != 0, a + 2 == 0, (int *)4 == (int *)4, &a[0] < &a[1], a + 2 > a,
            &g == &h, &g + 1 == &h + 1, (void *)&g == (void *)f, "ab" == "abc", !&g, !(int *)0,
            &g && 1, 0 || &g, &g ? 5 : 6, (_Bool)(a + 2), (_Bool)(int *)4 + 1, !&wd, (_Bool)&wd };
int x1 = (int)(&g == 0) + 3;
long x2 = (long)&g + (&g == 0);
double x3 = &g != 0;
_Bool x4 = &g == 0;
_Bool x5 = (_Bool)(a + 2);
struct T { int m; int bf : 2; _Bool b : 1; } x6 = { (_Bool)(a + 1), &g != 0, (_Bool)&h };
int *x7 = (&g != 0) ? &h : 0;
static int pick(void) {
  static int y = (&a[1] == a + 1) * 10 + !(&s.n == 0);
  return y;
}
int main(void) {
  for (unsigned i = 0; i < sizeof v / sizeof v[0]; i++) printf("%d ", v[i]);
  printf("\n%d %d %g %d %d %d %d %d %d %d\n", x1, x2 == (long)&g, x3, x4, x5, x6.m, x6.bf, x6.b,
         x7 == &h, pick());
  return 0;
}
