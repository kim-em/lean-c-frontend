/* emitc-target: x86_64-linux */
/* gcc-flags: -frounding-math */
/* x87 long double in the scope of #pragma STDC FENV_ACCESS ON: the four
   rounding modes (the x87 rounding control, which fesetround sets with
   SSE's) and the exception flags of arithmetic, conversions and
   comparisons (no C operation computes an x87 sqrt). */
#include <fenv.h>
#include <float.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON
static void pbits(long double x) {
  union { long double f; unsigned char c[16]; } v;
  v.f = x;
  for (int i = 9; i >= 0; i--) printf("%02x", v.c[i]);
  printf("\n");
}
#define N 64
static long double r[N];
static int fl[N];
static double d[8];
static float f[8];
static int k;
static void note(long double x) {
  r[k] = x;
  fl[k++] = !!fetestexcept(FE_INVALID) * 10000 + !!fetestexcept(FE_DIVBYZERO) * 1000
    + !!fetestexcept(FE_OVERFLOW) * 100 + !!fetestexcept(FE_UNDERFLOW) * 10 + !!fetestexcept(FE_INEXACT);
  feclearexcept(FE_ALL_EXCEPT);
}
int main(void) {
  static const int modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
  volatile long double one = 1, three = 3, z = 0, mx = LDBL_MAX, mn = LDBL_MIN;
  volatile __int128 big = ((__int128)1 << 100) + 1;
  feclearexcept(FE_ALL_EXCEPT);
  for (int i = 0; i < 4; i++) {
    fesetround(modes[i]);
    note(one / three);
    note(-one / three);
    note(mx + mx);
    note(-mx * three);
    note(mn / three);
    note(one + three);
    note(big);
    note(-(long double)big);
    note((long double)0.1);
    d[i] = (double)(one / three); note(0);
    f[i] = (float)(-one / three); note(0);
    d[i + 4] = (double)(mn * 3); note(0);
  }
  fesetround(FE_TONEAREST);
  note(one / z);
  note(z / z);
  /* The comparisons themselves, on a quiet NaN made before the flags are
     cleared: < raises invalid, == does not. */
  volatile long double qn = z / z;
  feclearexcept(FE_ALL_EXCEPT);
  int c = qn < one; note(c);
  int e = qn == one; note(e);
  for (int i = 0; i < k; i++) { if (r[i] != r[i]) printf("nan\n"); else pbits(r[i]); printf("%05d\n", fl[i]); }
  for (int i = 0; i < 4; i++) printf("%a %a %a\n", d[i], (double)f[i], d[i + 4]);
  return 0;
}
