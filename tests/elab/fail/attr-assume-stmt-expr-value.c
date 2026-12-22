/* expect: expr.undeclared -std=gnu23 at 4:40 count 1 */
/* And on the expression statement that gives a statement expression its
   value (#520). */
int f(int x) { return ({ [[gnu::assume(undeclared_g)]] x; }); }
