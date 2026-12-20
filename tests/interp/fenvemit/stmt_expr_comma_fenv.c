/* expect-exit: 0 */
/* A comma expression whose left operand is a floating-point operation, as
   the final expression of a statement expression, in the scope of
   `#pragma STDC FENV_ACCESS ON` (Codex review of the restore of #392 and
   #412): each division is kept, and raises its exception, though GCC, which
   ignores the pragma, folds the comma to its lvalue and drops the division. So the
   statement expression is not an lvalue here. */
#include <fenv.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON
int main(void) {
  double one = 1.0, zero = 0.0, three = 3.0;
  int x = 3;
  feclearexcept(FE_ALL_EXCEPT);
  int y = ({ (one / zero, x); });
  int z = fetestexcept(FE_DIVBYZERO) != 0;
  feclearexcept(FE_ALL_EXCEPT);
  int w = ({ (one / three, x); });
  int v = fetestexcept(FE_INEXACT) != 0;
  printf("%d %d %d %d\n", y, z, w, v);
  return z && v ? 0 : 1;
}
