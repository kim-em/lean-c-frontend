/* A parameter's outermost bound in the scope of FENV_ACCESS: the division
   it discards still raises its exception on entry (#189 review). */
#include <fenv.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON
static int f(double x, double y, int n, int a[((void)(x / y), n++)]) { return n + (a != 0); }
int main(void) {
  int z[2] = {0, 0};
  feclearexcept(FE_ALL_EXCEPT);
  int r = f(1.0, 0.0, 1, z);
  printf("%d %d\n", r, fetestexcept(FE_DIVBYZERO) != 0);
  return 0;
}
