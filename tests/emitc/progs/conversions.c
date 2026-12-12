/* Explicit and implicit conversions. */
#include <stdio.h>
int main(void) {
  _Bool b1 = 5, b2 = 0.0, b3 = (_Bool)0.5;
  char *p = 0;
  _Bool bp = p;
  long l = 0x123456789L;
  int t = (int)l;
  short s = (short)l;
  unsigned char uc = (unsigned char)-1;
  signed char sc = (signed char)200;
  double d = 3;
  float f = d;
  unsigned long ul = -1;
  int fromull = (int)18446744073709551615ULL;
  printf("%d %d %d %d\n", b1, b2, b3, bp);
  printf("%d %d %d %d\n", t, s, uc, sc);
  printf("%g %g %lu %d\n", d, f, ul, fromull);
  void *vp = &t;
  int *ip = vp;
  long addr = (long)ip;
  int *back = (int *)addr;
  printf("%d %d\n", *ip, *back == t);
  (void)vp;
  return uc - 250;
}
