/* emitc-target: x86_64-linux. long double as the x87 80-bit extended format (x86-64): arithmetic,
   compound assignment, increments, conversions from the other floating
   types, layout. The bits are printed through the representation: the 10
   bytes of the encoding (the 6 of padding are not read). */
#include <float.h>
#include <stdio.h>
static void pbits(long double x) {
  union { long double f; unsigned char c[16]; } v;
  v.f = x;
  for (int i = 9; i >= 0; i--) printf("%02x", v.c[i]);
  printf("\n");
}
long double third = 1.0L / 3;
static long double tab[6] = { 1.5L, -0.0L, LDBL_MAX, 0.1L, LDBL_TRUE_MIN, LDBL_MIN };
struct S { char c; long double x; short s; } s = { 'a', 2.5L, 7 };
_Static_assert(sizeof(long double) == 16, "size");
_Static_assert(_Alignof(long double) == 16, "alignment");
_Static_assert(sizeof(struct S) == 48, "struct size");
_Static_assert(__builtin_offsetof(struct S, x) == 16, "offset");
_Static_assert(LDBL_MANT_DIG == 64, "x87");
_Static_assert(LDBL_MAX_EXP == 16384, "x87 exponent");
long double half(long double x) { return x / 2; }
long double sum(int n, const long double *p) {
  long double t = 0;
  for (int i = 0; i < n; i++) t += p[i];
  return t;
}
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
  pbits(tab[5] - tab[4]); pbits(tab[5] / 3); pbits(tab[4] * 3); pbits(LDBL_EPSILON + 1);
  pbits(1 + LDBL_EPSILON / 2); pbits(1 + LDBL_EPSILON / 2 + LDBL_EPSILON / 4);
  pbits(0x1.fffffffffffffffep0L + 0x1p-64L);
  volatile long double z = 0.0L, one = 1.0L, big = 1e4930L;
  pbits(one / z); pbits(-one / z); pbits(big * 10); pbits(-big * 10); pbits(1 / big / big);
  pbits(z * -1); pbits(z - z); pbits(-z - z);
  pbits((long double)(float)0.1L); pbits((long double)(double)0.1L);
  pbits((long double)0.1f); pbits((long double)0.1); pbits((long double)DBL_TRUE_MIN);
  pbits(__builtin_infl()); pbits(__builtin_huge_vall());
  pbits(sum(6, tab));
  long double x = 1;
  for (int i = 0; i < 70; i++) x = x * 3 / 2;
  pbits(x);
  printf("%d %d\n", (int)sizeof s, s.s);
  printf("%d %d %d\n", (int)sizeof(long double), (int)_Alignof(long double), (int)sizeof(long double[3]));
  return 0;
}
