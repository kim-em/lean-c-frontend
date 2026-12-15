/* expect-unsupported: fenv-printf */
/* printf of a floating value in a rounding mode other than to nearest
   (glibc rounds the conversion in the current mode): not modelled. */
#include <fenv.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON
static volatile double one = 1.0, three = 3.0;
int main(void) {
  fesetround(FE_UPWARD);
  printf("%.3f\n", one / three);
  return 0;
}
