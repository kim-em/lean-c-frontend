/* A free NaN sign survives a bit-field write to its sign byte that leaves
   the sign bit (decision 73b, docs/INTERP.md, Floating point): bit 56 of a
   double, in its exponent, is written, so the sign of 0/0 stays free and
   both are printed. The expect file lists both. */
#include <stdio.h>
union u {
  double d;
  struct { unsigned long long lo : 56, b56 : 1, hi : 7; } s;
};
int main(void) {
  volatile double z = 0.0;
  union u x;
  x.d = z / z;
  x.s.b56 = 1;
  printf("%f\n", x.d);
  return 0;
}
