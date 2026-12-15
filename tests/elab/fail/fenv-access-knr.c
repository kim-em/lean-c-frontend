/* expect: unsupported.fenv-access at 7:1 count 1 */
/* In the scope of #pragma STDC FENV_ACCESS ON, an old-style definition with
   a float parameter is not supported: the conversion of its promoted
   argument to float would round in the dynamic rounding mode, and no node
   of the AST carries it. */
#pragma STDC FENV_ACCESS ON
double f(x) float x; { return x; }
double g(x) double x; { return x; }
