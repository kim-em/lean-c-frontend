/* expect: decl.auto-type */
int x;
void f(void) { __auto_type *p = &x; }
