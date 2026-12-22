/* expect: expr.undeclared at 4:47 count 1 */
/* And on a label, where GCC 14 ignores it (#520); the label is defined. */
int f(int x) {
  if (x) goto lab; lab: __attribute__((assume(undeclared_q))); return x;
}
