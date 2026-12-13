/* The parts of complex objects, declared or allocated, may be accessed as
   objects of the corresponding real type; a store to a part through
   __real__ or __imag__ makes allocated storage a complex object, and one
   through a real lvalue keeps it complex. */
#include <stdio.h>
#include <stdlib.h>
int main(void) {
  double _Complex z = __builtin_complex(1.0, 2.0);
  double *p = (double *)&z;
  p[1] = 5.0;
  printf("%g %g %g\n", p[0], __real__ z, __imag__ z);
  float _Complex *h = malloc(2 * sizeof *h);
  if (!h) return 1;
  h[0] = __builtin_complex(1.5f, -1.5f);
  h[1] = h[0] * 2.0f;
  __imag__ h[1] = 7.0f;
  ((float *)h)[2] = 4.0f;
  float _Complex w = h[1];
  printf("%g %g %g\n", __real__ w, __imag__ w, ((float *)h)[1]);
  double _Complex *q = malloc(sizeof *q);
  if (!q) return 1;
  __real__ *q = 1.0;
  __imag__ *q = 2.0;
  double _Complex v = *q;
  printf("%g %g\n", ((double *)q)[1], __real__ v + __imag__ v);
  free(h);
  free(q);
  return 0;
}
