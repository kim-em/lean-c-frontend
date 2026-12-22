/* expect-ub: signed-overflow */
/* The condition of a conditional expression that a statement expression
   folds to an lvalue, when it is an integer constant expression, but not
   one whose evaluation overflows: that is evaluated at run time, as
   outside the statement expression (#447 review). */
int main(void) { int a = 1, b = 2; return ({ (2147483647 + 1) ? a : b; }); }
