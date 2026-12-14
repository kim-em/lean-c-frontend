/* long double as binary64: arithmetic, conversions, literals, layout. */
#include <float.h>
#include <stdio.h>
long double third = 1.0L / 3;
static long double tab[4] = { 1.5L, -0.0L, LDBL_MAX, 0.1L };
struct S { char c; long double x; short s; } s = { 'a', 2.5L, 7 };
_Static_assert(sizeof(long double) == 8, "size");
_Static_assert(_Alignof(long double) == 8, "alignment");
_Static_assert(sizeof(struct S) == 24, "struct size");
_Static_assert(__builtin_offsetof(struct S, s) == 16, "offset");
_Static_assert(sizeof(long double _Complex) == 16, "complex size");
long double half(long double x) { return x / 2; }
int main(void) {
  long double b = third * 3;
  double d = 0.1;
  long double c = d + b;
  float f = 1.25f;
  long double e = 7;
  e /= 3; e++; e -= f; e *= -2;
  long long i = (long long)(c * 1e15L);
  unsigned long long u = (unsigned long long)LDBL_MAX_EXP;
  long double big = 9007199254740993LL;  /* rounds to binary64 */
  printf("%a %a %a %a\n", (double)b, (double)c, (double)half(tab[0]), (double)tab[3]);
  printf("%a %lld %llu %a\n", (double)e, i, u, (double)big);
  printf("%d %d %d\n", (int)sizeof s, s.s, tab[1] == 0 && 1 / tab[1] < 0);
  printf("%d %d %d %d\n", e > -5.0L, c != d, (float)c == (float)d, !tab[1]);
  printf("%a %a\n", (double)(tab[2] * 2), (double)(0.1L - 0.1));
  return 0;
}
