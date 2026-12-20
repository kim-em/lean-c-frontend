/* expect: expr.not-lvalue */
/* Nor a cast to another type (#392, as in GCC). */
void f(void) { int x; __extension__ ({ (long)x; }) = 3; }
