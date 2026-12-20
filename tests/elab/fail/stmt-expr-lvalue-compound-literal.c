/* expect: expr.not-lvalue */
/* A compound literal, even inside the lvalue, makes it a value, as in GCC
   (#392). */
void f(void) { int a[2]; __extension__ ({ a[(int){0}]; }) = 1; }
