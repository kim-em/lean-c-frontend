/* expect-ub: effective-type */
/* An array of two doubles has the representation of a double _Complex, but
   it is not a complex object: reading it as one is undefined. */
#include <stdio.h>
int main(void) {
  double a[2] = { 1.0, 2.0 };
  double _Complex z = *(double _Complex *)(void *)a;
  printf("%g\n", __real__ z);
  return 0;
}
