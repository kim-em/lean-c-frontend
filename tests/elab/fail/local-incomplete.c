/* expect: decl.incomplete-object */
struct S;
void f(void) { struct S s; }
