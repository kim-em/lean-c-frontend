/* Exact conversions between long double and the 128-bit integers,
   correctly rounded, never through double. */
#include <stdio.h>
#include "bits.h"
typedef unsigned __int128 u128;
typedef __int128 i128;
static void p128(u128 x) { printf("%016llx%016llx\n", (unsigned long long)(x >> 64), (unsigned long long)x); }
static long double sa = (long double)(((u128)1 << 127) + 12345);
static long double sb = -((i128)1 << 120);
static long double sc = (long double)(((u128)1 << 113) + 3);   /* a tie: to even */
static i128 sd = (i128)1.5e30L;
static u128 se = (u128)3.4e38L;
int main(void) {
  volatile u128 a = ((u128)1 << 127) + 12345;
  volatile u128 b = ((u128)1 << 113) + 1;   /* exactly half an ulp: to even */
  volatile u128 c = ((u128)1 << 113) + 3;
  volatile u128 d = ~(u128)0;
  volatile i128 e = -((i128)1 << 112) - 1;
  volatile i128 f = (i128)0x123456789abcdefLL * 0x1000000000LL + 77;
  pbits(a); pbits(b); pbits(c); pbits(d); pbits(e); pbits(f);
  pbits(sa); pbits(sb); pbits(sc);
  volatile long double x = 1.5e30L, y = -1.0e38L, w = 3.4e38L, v = 123456789012345678901234567890.75L;
  p128((u128)(i128)x); p128((u128)(i128)y); p128((u128)w); p128((u128)(i128)v);
  p128((u128)sd); p128(se);
  printf("%d\n", (long double)a == (long double)(a - 1));
  return 0;
}
