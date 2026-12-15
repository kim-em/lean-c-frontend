/* expect-unsupported: fenv-flags */
/* A flag tested after an operation outside the scope of #pragma STDC
   FENV_ACCESS ON, whose flags C leaves undefined (C11 7.6.1p2: the
   operation may have been moved or removed): the interpreter does not know
   them, and reports the test as unsupported rather than guess. */
#include <fenv.h>
#include <stdio.h>
static volatile double one = 1.0, three = 3.0;
static double third(void) { return one / three; }
int main(void) {
  feclearexcept(FE_ALL_EXCEPT);
  double r = third();
  printf("%d\n", fetestexcept(FE_INEXACT) != 0);
  return r > 0.0;
}
