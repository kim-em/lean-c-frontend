/* #pragma STDC FENV_ACCESS (C11 7.6.1) where C allows it: at file scope,
   between external declarations, and at the start of a compound statement
   or statement expression, before its declarations and statements (after
   other pragmas); ON, OFF and DEFAULT. A pragma lasts to the end of the
   compound statement or translation unit. tests/LeanCFrontendTests/Bodies.lean
   checks which operations it marks. */
int fesetround(int);
#pragma STDC FENV_ACCESS ON
static double third = 1.0 / 3.0;
double f(double x) {
  return x / 3.0;
}
#pragma STDC FENV_ACCESS OFF
double g(double x, int n) {
#pragma STDC FP_CONTRACT OFF
#pragma STDC FENV_ACCESS ON
  double y = x * n;
  {
    _Pragma("STDC FENV_ACCESS DEFAULT")
    y += 0.5;
  }
  for (int i = 0; i < n; i++) {
#   pragma STDC FENV_ACCESS OFF
    y -= i;
  }
  return y + __extension__ ({ _Pragma("STDC FENV_ACCESS OFF") x * 2.0; });
}
#pragma STDC FENV_ACCESS DEFAULT
int h(double x, int up, int nearest) {
  int r = 0;
  {
#pragma STDC FENV_ACCESS ON
    static const float big = 1e30f * 1e10f;
    fesetround(up);
    r = (float)x > big;
    fesetround(nearest);
  }
  return r + (third > 0.3);
}
