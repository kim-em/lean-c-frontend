/* expect: expr.not-lvalue */
/* GCC folds a comma expression whose left operand has no side effects to
   its right operand's lvalue, not this one (#392). */
int g(void);
void f(void) { int x; __extension__ ({ (g(), x); }) = 3; }
