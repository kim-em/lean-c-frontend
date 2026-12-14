/* expect: unsupported.pragma at 7:1 count 7 */
/* #pragma STDC FENV_ACCESS ON is rejected wherever it appears (C11 7.6.1p2
   allows it outside external declarations and before all explicit
   declarations and statements of a compound statement), so every accepted
   program runs in the default floating-point environment: round to nearest,
   status flags not read. */
#pragma STDC FENV_ACCESS ON
#pragma STDC FENV_ACCESS OFF
double f(double x) {
#pragma STDC FENV_ACCESS ON
  return x + 1.0;
}
double g(double x) {
  {
    #  pragma   STDC	FENV_ACCESS	ON
    x *= 3.0;
  }
  _Pragma("STDC FENV_ACCESS ON") return x;
}
struct S {
#pragma STDC FENV_ACCESS ON
  int m;
};
/* An on-off switch other than OFF or DEFAULT is not accepted either. */
#pragma STDC FENV_ACCESS
#pragma STDC FENV_ACCESS on
int h(int c) {
  if (c)
#pragma STDC FENV_ACCESS DEFAULT
    return 1;
  return 0;
}
