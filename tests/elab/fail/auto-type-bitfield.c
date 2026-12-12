/* expect: decl.auto-type */
struct S { int b : 3; } s;
void f(void) { __auto_type v = s.b; }
