/* expect: expr.not-lvalue */
/* So does one that is not evaluated (#392, as in GCC). */
void f(void) { int a[2]; __extension__ ({ a[sizeof (int){0} - sizeof (int)]; }) = 1; }
