/* expect: init.not-constant */
void f(void) { int y; static int *p = &y; }
