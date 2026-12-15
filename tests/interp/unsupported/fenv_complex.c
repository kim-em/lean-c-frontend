/* expect-unsupported: fenv-access */
/* Complex multiplication in the scope of #pragma STDC FENV_ACCESS ON (its
   rounding and exceptions in the dynamic mode are not modelled). */
#pragma STDC FENV_ACCESS ON
static volatile double _Complex a = 1.0, b = 3.0;
int main(void) {
  double _Complex c = a * b;
  return __real__ c > 0.0;
}
