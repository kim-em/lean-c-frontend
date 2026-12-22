/* A free sign kept through an infinity (decision 73b, docs/INTERP.md,
   Floating point): clearing the quiet bit of 0/0 (x86's fff8...) makes an
   infinity, copied as a double, then setting it again makes a NaN with
   the free sign, so both are printed. The expect file lists both. */
#include <stdio.h>
int main(void) {
  volatile double z = 0.0;
  double q = z / z, d;
  unsigned char *p = (unsigned char *)&q, *e = (unsigned char *)&d;
  p[6] &= 0xf7;
  d = q;
  e[6] |= 0x08;
  printf("%f\n", d);
  return 0;
}
