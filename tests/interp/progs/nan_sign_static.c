/* A static NaN whose folding is free (decision 73b, docs/INTERP.md,
   Floating point): its bytes do not record the free sign, so both signs
   of every NaN are printed, also of a NaN whose sign is fixed. The expect
   file lists the four results. */
#include <stdio.h>
static double n = 0.0 / 0.0;
int main(void) {
  printf("%f %f\n", n, __builtin_nan(""));
  return 0;
}
