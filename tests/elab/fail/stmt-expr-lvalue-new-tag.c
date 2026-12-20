/* expect: expr.not-lvalue */
/* So does a tag first declared there (#392, as in GCC). */
void f(void) { int a[16]; __extension__ ({ a[sizeof (struct T *)]; }) = 3; }
