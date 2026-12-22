/* expect: expr.undeclared -std=c23 at 3:30 count 1 */
/* And before an expression statement, where GCC 14 ignores it (#520). */
int f(int x) { [[gnu::assume(undeclared_d)]] x++; return x; }
