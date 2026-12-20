/* expect: expr.not-lvalue */
/* A statement expression with other statements is its value (#392, as in GCC). */
void f(void) { int x; __extension__ ({ int y = 0; (void)y; x; }) = 1; }
