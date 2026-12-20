/* expect: expr.not-lvalue */
/* A type declared in the statement expression's scope, even without a
   tag, makes it a value, as in GCC (#392). */
void f(void) { int a[8]; __extension__ ({ a[sizeof (struct { int i; }) - 4]; }) = 3; }
