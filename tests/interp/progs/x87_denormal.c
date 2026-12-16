/* emitc-target: x86_64-linux. x87 long double: subnormal values (gradual underflow at 2^-16445) and
   pseudo-denormals (biased exponent 0 with the integer bit set), which
   every operation reads as the normal value of biased exponent 1. */
#include <float.h>
#include <stdio.h>
#include <string.h>
static void pbits(long double x) {
  union { long double f; unsigned char c[16]; } v;
  v.f = x;
  for (int i = 9; i >= 0; i--) printf("%02x", v.c[i]);
  printf("\n");
}
static long double mk(unsigned long long m, unsigned short se) {
  long double x;
  unsigned char b[16] = { 0 };
  memcpy(b, &m, 8);
  memcpy(b + 8, &se, 2);
  memcpy(&x, b, 16);
  return x;
}
int main(void) {
  volatile long double tm = LDBL_TRUE_MIN, mn = LDBL_MIN, vone = 1;
  pbits(tm); pbits(tm * 2); pbits(tm * 3 / 2); pbits(tm / 2); pbits(tm * 5 / 2 / 2);
  pbits(mn / 2); pbits(mn - tm); pbits(mn / 3); pbits(mn * 0x1p-63L); pbits(mn * 0x1p-64L);
  pbits(mn / 3 * 3); pbits((mn - tm) + tm); pbits(1e-4935L); pbits(-3e-4950L);
  long double pd = mk(0x8000000000000001ULL, 0), npd = mk(0x8000000000000000ULL, 0x8000);
  pbits(pd); pbits(npd); pbits(-pd); pbits(-npd);
  pbits(pd + 0); pbits(pd * vone); pbits(pd - mn); pbits(npd + 0); pbits(pd / 2);
  printf("%d %d %d %d %d\n", pd == mn + tm, npd == -mn, pd > mn, npd < 0, pd != 0);
  printf("%a %a %d %lld\n", (double)pd, (float)npd, (int)(pd * 1e4932L), (long long)(pd * 0x1p16000L * 0x1p440L));
  printf("%La %Lg %La %Lg\n", pd, pd, npd, npd);
  printf("%.20Lg %.20Lg %Le %Lf\n", mk(0xffffffffffffffffULL, 0), mk(0xc000000000000000ULL, 0), npd, mk(0x8000000000000000ULL, 0));
  pbits((long double)(double)pd);
  return 0;
}
