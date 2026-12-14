/* expect: unsupported.pragma -std=c23 at 4:1 count 5 */
/* C23 7.6.2: FENV_ROUND with a direction other than FE_TONEAREST or
   FE_DYNAMIC (the dynamic mode, round to nearest here) is rejected. */
#pragma STDC FENV_ROUND FE_UPWARD
#pragma STDC FENV_ROUND FE_TONEAREST
#pragma STDC FENV_ROUND FE_DYNAMIC
double f(double x) {
#pragma STDC FENV_ROUND FE_DOWNWARD
  return x / 3.0;
}
double g(double x) {
#pragma STDC FENV_ROUND FE_TOWARDZERO
  return x / 3.0;
}
#pragma STDC FENV_ROUND FE_TONEARESTFROMZERO
#pragma STDC FENV_ROUND
