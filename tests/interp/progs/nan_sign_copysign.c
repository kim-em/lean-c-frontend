/* A free sign carried by a number (decision 73b, docs/INTERP.md, Floating
   point): copysign(1.0, 0/0) has the NaN's free sign, which copysign gives
   a NaN, so both signs are printed. The expect file lists both. */
#include <stdio.h>
int main(void) {
  volatile double z = 0.0;
  double q = z / z;
  double one = __builtin_copysign(1.0, q);
  printf("%f\n", __builtin_copysign(__builtin_nan(""), one));
  return 0;
}
