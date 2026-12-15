/* long double as IEEE binary128 (AArch64): arithmetic, comparisons,
   conversions, compound assignment, increments, layout. */
#include <float.h>
#include <stdio.h>
#include "bits.h"
long double third = 1.0L / 3;
static long double tab[5] = { 1.5L, -0.0L, LDBL_MAX, 0.1L, LDBL_TRUE_MIN };
struct S { char c; long double x; short s; } s = { 'a', 2.5L, 7 };
_Static_assert(sizeof(long double) == 16, "size");
_Static_assert(_Alignof(long double) == 16, "alignment");
_Static_assert(sizeof(struct S) == 48, "struct size");
_Static_assert(__builtin_offsetof(struct S, x) == 16, "offset");
_Static_assert(LDBL_MANT_DIG == 113, "binary128");
long double half(long double x) { return x / 2; }
int main(void) {
  long double b = third * 3;
  double d = 0.1;
  long double c = d + b;
  float f = 1.25f;
  long double e = 7;
  e /= 3; e++; e -= f; e *= -2; e--;
  pbits(third); pbits(b); pbits(c); pbits(e); pbits(half(tab[0]));
  pbits(tab[2] * 2); pbits(tab[2] / tab[4]); pbits(tab[4] / 2); pbits(tab[4] * 0.5L);
  pbits(-tab[1]); pbits(tab[3] - 0.1); pbits(1e4000L * 1e-4000L);
  volatile long double z = 0.0L, one = 1.0L;
  pbits(one / z); pbits(-one / z); pbits(LDBL_MIN - LDBL_TRUE_MIN); pbits(LDBL_EPSILON + 1);
  pbits((long double)(float)0.1L); pbits((long double)(double)0.1L);
  long long i = (long long)(c * 1e15L);
  unsigned long long u = (unsigned long long)(LDBL_MAX_EXP * 1.5L);
  printf("%lld %llu %d %d\n", i, u, (int)-2.75L, (int)(unsigned char)200.9L);
  printf("%a %a %a\n", (double)third, (double)tab[3], (double)(float)tab[3]);
  printf("%d %d %d %d\n", e > -5.0L, c != d, (float)c == (float)d, !tab[1]);
  printf("%d %d %d %d %d\n", tab[3] < 0.1, tab[3] > 0.1, tab[3] == 0.1L, tab[1] == 0, one / z > LDBL_MAX);
  printf("%d %d\n", (int)sizeof s, s.s);
  _Bool bl = 0.5L;
  printf("%d %d\n", bl, (_Bool)tab[1]);
  return 0;
}
