/* expect: decl.vm-linkage */
void f(int n) { extern int (*p)[n]; (void)p; }
