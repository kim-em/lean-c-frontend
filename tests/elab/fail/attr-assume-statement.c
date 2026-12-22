/* expect: expr.undeclared -std=c23 at 4:17 count 1 */
/* And before another statement, where GCC 14 ignores it (#520). */
int f(int x) {
  [[gnu::assume(undeclared_i)]] return x;
}
