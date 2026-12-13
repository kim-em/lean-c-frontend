/* expect: decl.vla-static */
void f(int n) { static int a[n]; (void)a; }
