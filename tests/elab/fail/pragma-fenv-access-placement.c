/* expect: pragma.fenv-access-placement ub at 12:1 count 4 */
/* C11 7.6.1p2: #pragma STDC FENV_ACCESS occurs outside external
   declarations or before all explicit declarations and statements of a
   compound statement; elsewhere the behaviour is undefined, which the
   frontend diagnoses (GCC ignores the pragma). Pragmas before the first
   declaration or statement, other pragmas included, are at the start. */
#pragma STDC FENV_ACCESS ON
#pragma STDC FENV_ACCESS OFF
double f(double x) {
  double y = x;
  /* After a declaration. */
#pragma STDC FENV_ACCESS ON
  return x + y;
}
double g(double x) {
#pragma STDC FP_CONTRACT OFF
#pragma STDC FENV_ACCESS ON
  {
    #  pragma   STDC	FENV_ACCESS	OFF
    x *= 3.0;
  }
  /* After a statement. */
  _Pragma("STDC FENV_ACCESS ON") return x;
}
double h(double x) {
  ({ x += 1.0; _Pragma("STDC FENV_ACCESS ON") x; });
  return x;
}
struct S {
#pragma STDC FENV_ACCESS ON
  int m;
};
