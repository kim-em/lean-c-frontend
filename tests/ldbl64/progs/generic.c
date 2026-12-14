/* long double and double are different types: _Generic tells them apart,
   and the usual arithmetic conversions give long double. */
#include <stdio.h>
#define K(x) _Generic((x), float: 1, double: 2, long double: 3, default: 0)
long double ld; double d; float f;
int main(void) {
  printf("%d %d %d %d %d %d\n", K(ld), K(d), K(ld + d), K(f * ld), K(1.0L), K(ld + 1));
  printf("%d %d\n", _Generic(&ld, long double *: 1, double *: 2), K(+ld));
  printf("%d %d\n", __builtin_types_compatible_p(long double, double),
         __builtin_types_compatible_p(long double, long double));
  printf("%d %d %d %d %d %d\n", K(__builtin_inf()), K(__builtin_inff()), K(__builtin_infl()),
         K(__builtin_huge_vall()), K(__builtin_nanl("")), K(__builtin_nan("")));
  return 0;
}
