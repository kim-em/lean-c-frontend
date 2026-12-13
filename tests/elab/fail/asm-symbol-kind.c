/* expect: decl.redeclared */
int f(void) { return 0; }
int x __asm__("f") = 1;
