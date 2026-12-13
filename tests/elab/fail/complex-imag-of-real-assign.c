/* expect: expr.not-lvalue */
double x;
void f(void) { __imag__ x = 1; }
