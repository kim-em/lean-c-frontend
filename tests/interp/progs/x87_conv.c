/* emitc-target: x86_64-linux. x87 long double: conversions to and from the integer types (those of
   __int128 exact, never through double) and to float and double, rounded
   to nearest. */
#include <float.h>
#include <stdio.h>
#include <stdint.h>
static void pbits(long double x) {
  union { long double f; unsigned char c[16]; } v;
  v.f = x;
  for (int i = 9; i >= 0; i--) printf("%02x", v.c[i]);
  printf("\n");
}
static void p128(unsigned __int128 v) {
  printf("%016llx%016llx\n", (unsigned long long)(v >> 64), (unsigned long long)v);
}
int main(void) {
  volatile long long m = INT64_MAX, n = INT64_MIN;
  volatile unsigned long long um = UINT64_MAX, uh = 1ULL << 63;
  pbits(m); pbits(n); pbits(um); pbits(uh); pbits(um - 1); pbits((unsigned)4000000000u);
  pbits(-7); pbits((short)-1); pbits((unsigned char)255); pbits((_Bool)1);
  volatile __int128 big = ((__int128)1 << 100) + 1, nbig = -big;
  volatile unsigned __int128 ubig = ~(unsigned __int128)0;
  pbits(big); pbits(nbig); pbits(ubig); pbits((__int128)((unsigned __int128)1 << 127));
  pbits(((__int128)1 << 64) + 0x401); pbits(((__int128)1 << 64) + 0x400); pbits(((__int128)1 << 64) + 0xc00);
  volatile long double a = 0x1.fffffffffffffffep63L, b = -0x1p63L, c = 0x1p100L + 0x1p40L;
  printf("%llu %lld\n", (unsigned long long)a, (long long)b);
  p128((unsigned __int128)c); p128((unsigned __int128)(__int128)-c);
  p128((unsigned __int128)(1.0e38L)); p128((unsigned __int128)(__int128)(-1.7e38L));
  printf("%d %d %d %u %d\n", (int)-2.75L, (int)2.999999L, (int)(unsigned char)200.9L, (unsigned)4e9L, (short)-32768.9L);
  printf("%lld %llu\n", (long long)-9.2233720368547758e18L, (unsigned long long)1.8446744073709551615e19L);
  _Bool bl = 0.5L, bz = -0.0L, bn = LDBL_TRUE_MIN;
  printf("%d %d %d\n", bl, bz, bn);
  volatile long double t = 1.0L / 3, tie = 1 + 0x1p-24L, tie2 = 1 + 0x3p-24L, ovf = 1e300L * 1e300L;
  printf("%a %a %a %a\n", (double)t, (float)t, (double)tie, (float)tie);
  printf("%a %a %a %a\n", (float)tie2, (double)ovf, (float)1e39L, (double)1e-320L);
  printf("%a %a %a\n", (double)LDBL_TRUE_MIN, (double)-LDBL_MAX, (float)(1 + 0x1p-24L + 0x1p-60L));
  printf("%a %a\n", (double)(0x1.fffffffffffff8p0L), (double)(0x1.fffffffffffff7ffp0L));
  return 0;
}
