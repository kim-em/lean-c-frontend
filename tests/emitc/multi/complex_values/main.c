#include <stdio.h>
extern double _Complex unit_i;
double _Complex cmul(double _Complex, double _Complex);
float _Complex fconj(float _Complex);
double norm2(double _Complex);
int main(void) {
  double _Complex z = cmul(3.0 + 4.0i, unit_i);
  float _Complex w = fconj(1.5f + 2.0fi);
  printf("%g %g %g %g %g\n", __real__ z, __imag__ z, (double)__real__ w, (double)__imag__ w, norm2(z));
  return 0;
}
