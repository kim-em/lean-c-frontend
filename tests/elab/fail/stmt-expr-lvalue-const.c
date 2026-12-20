/* expect: expr.not-lvalue */
/* The value of a statement expression whose lvalue is qualified is the
   lvalue's value, as in GCC (#392): not an lvalue. */
void f(void) { const int c = 1; __extension__ ({ c; }) = 2; }
