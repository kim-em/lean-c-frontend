/* expect: pragma.stdc-malformed ub at 6:1 count 3 */
/* C11 6.10.6p2: a standard pragma (STDC) other than those of the standard,
   here FENV_ACCESS without an on-off switch, or with one in lower case or
   followed by more tokens, has undefined behaviour, which the frontend
   diagnoses. */
#pragma STDC FENV_ACCESS
#pragma STDC FENV_ACCESS on
double f(double x) {
#pragma STDC FENV_ACCESS ON OFF
  return x;
}
