/* A discarded cast to a variably modified type whose operand is an
   operation with the fenvAccess flag (`vlaBoundExpr`, #161): --emit=c must
   keep the division and its conversion, which raise FE_INEXACT, as the
   right operand of a comma whose value is discarded (Codex review of
   #183: they were printed unprotected, and GCC dropped them). */
#include <fenv.h>
#include <stdio.h>
#pragma STDC FENV_ACCESS ON
int main(void) {
  int n = 2;
  feclearexcept(FE_ALL_EXCEPT);
  (int (*)[n])(long)(1.0 / 3.0);
  printf("%d\n", fetestexcept(FE_INEXACT) != 0);
  return 0;
}
