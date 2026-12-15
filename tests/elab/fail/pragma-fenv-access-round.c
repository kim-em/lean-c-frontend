/* expect: unsupported.pragma -std=c23 at 7:1 count 2 */
/* C23 7.6.2: FENV_ROUND FE_TONEAREST sets a constant rounding mode, which
   the frontend does not model together with FENV_ACCESS ON (the dynamic
   mode): the two in the same scope are rejected, in either order. */
#pragma STDC FENV_ROUND FE_TONEAREST
double f(double x) {
#pragma STDC FENV_ACCESS ON
  return x / 3.0;
}
#pragma STDC FENV_ROUND FE_DYNAMIC
#pragma STDC FENV_ACCESS ON
double g(double x) {
#pragma STDC FENV_ROUND FE_TONEAREST
  return x / 3.0;
}
