/* long double is a type of its own: _Generic, usual arithmetic
   conversions, integer promotions with long double operands, <float.h>. */
#include <float.h>
#include <stdio.h>
#include "bits.h"
#define T(x) _Generic((x), float: "float", double: "double", long double: "long double", default: "other")
int main(void) {
  long double l = 1;
  printf("%s %s %s %s %s\n", T(l), T(l + 1), T(l * 1.0f), T(1.0 / l), T(0.5L));
  printf("%d %d %d %d\n", LDBL_MANT_DIG, LDBL_DIG, LDBL_MIN_EXP, LDBL_MAX_EXP);
  pbits(LDBL_MAX); pbits(LDBL_MIN); pbits(LDBL_EPSILON); pbits(LDBL_TRUE_MIN);
  char c = 'A'; short s = -3; unsigned u = 4000000000u;
  pbits(c + l); pbits(s * l); pbits(u / l);
  return 0;
}
