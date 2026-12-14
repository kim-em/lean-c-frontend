/* lean-cfront: -std=c23 */
/* The STDC pragmas that keep the default floating-point environment are
   accepted: FENV_ACCESS OFF and DEFAULT, FENV_ROUND FE_TONEAREST and
   FE_DYNAMIC, and FP_CONTRACT and CX_LIMITED_RANGE in every state. */
#pragma STDC FENV_ACCESS OFF
#pragma STDC FENV_ACCESS DEFAULT
#pragma STDC FP_CONTRACT ON
#pragma STDC FP_CONTRACT OFF
#pragma STDC FP_CONTRACT DEFAULT
#pragma STDC CX_LIMITED_RANGE ON
#pragma STDC CX_LIMITED_RANGE OFF
#pragma STDC FENV_ROUND FE_TONEAREST
#pragma STDC FENV_ROUND FE_DYNAMIC
double f(double x, double y, double z) {
#pragma STDC FENV_ACCESS OFF
#pragma STDC FP_CONTRACT OFF
#pragma STDC FENV_ROUND FE_DYNAMIC
  return x * y + z;
}
double g(double x) {
  {
    _Pragma("STDC FENV_ACCESS DEFAULT")
    x = x / 3.0;
  }
  return x;
}
