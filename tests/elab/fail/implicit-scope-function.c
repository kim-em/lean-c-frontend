/* expect: expr.undeclared -fpermissive gcc=-fpermissive at 5:18 */
/* Nor after the function body it is made in, at file scope (GCC 14:
   "'h' undeclared here"; #398). */
int k(void) { h(1); return 0; }
int (*p)(void) = h;
