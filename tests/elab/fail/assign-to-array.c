/* expect: expr.not-modifiable */
int a[2], b[2];
void f(void) { a = b; }
