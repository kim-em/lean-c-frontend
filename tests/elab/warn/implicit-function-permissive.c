/* expect: decl.implicit-function -fpermissive */
/* gcc: implicit declaration of function .g. */
int f(void) { return g(); }
