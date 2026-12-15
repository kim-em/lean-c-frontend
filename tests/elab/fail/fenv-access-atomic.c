/* expect: unsupported.fenv-access at 10:5 count 1 */
/* In the scope of #pragma STDC FENV_ACCESS ON, a floating-point compound
   assignment to an atomic object (a compare-and-exchange loop, whose
   operation has no node to carry the flag) is not supported. */
_Atomic double a;
_Atomic int n;
void f(double x) {
#pragma STDC FENV_ACCESS ON
  n += 1;
  a += x;
}
