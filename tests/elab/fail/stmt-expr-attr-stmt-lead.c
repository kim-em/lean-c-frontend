/* expect: expr.not-lvalue gcc13 at 7:30 */
/* (GCC before 13 ignores `assume`: gcc13.) */
/* An `assume` attribute statement before the value of a statement
   expression keeps it from being the lvalue of its value, as in GCC 14
   (#457; a null statement, `({ ; x; })`, does not). */
long x;
void f(void) { __extension__ ({ __attribute__((assume(1))); x; }) = 1; }
