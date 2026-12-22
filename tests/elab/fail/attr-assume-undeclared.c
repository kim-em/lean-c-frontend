/* expect: expr.undeclared at 4:38 count 1 */
/* GCC 14 types the argument of the statement attribute `assume`, which
   it does not evaluate (#520). */
int f(int x) { __attribute__((assume(undeclared_y > 0))); return x; }
