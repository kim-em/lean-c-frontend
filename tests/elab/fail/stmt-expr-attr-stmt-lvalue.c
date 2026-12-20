/* expect: expr.not-lvalue at 7:30 */
/* A trailing `fallthrough` attribute statement in a statement expression
   is a statement of its own, as in GCC 14 (#457): the statement
   expression is `void`, and not the lvalue of the expression before it
   (GCC: "invalid use of void expression"). */
long x;
void f(void) { __extension__ ({ x; __attribute__((fallthrough)); }) = 1; }
