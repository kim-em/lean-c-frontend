/* expect: stmt.for-decl */
void f(void) { for (static int i = 0; i < 1; ) ; }
