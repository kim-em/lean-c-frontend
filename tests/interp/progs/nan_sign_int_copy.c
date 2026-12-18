/* A free NaN sign copied through an integer (decision 73b, docs/INTERP.md,
   Floating point): the integer does not record it, so from then on both
   signs of every NaN are printed. The expect file lists both. */
#include <stdio.h>
#include <string.h>
int main(void) {
  volatile double z = 0.0;
  double q = z / z, r;
  unsigned long long i, j;
  memcpy(&i, &q, 8);
  j = i;
  memcpy(&r, &j, 8);
  printf("%f\n", r);
  return 0;
}
