/* expect: unsupported.vla-static */
void f(int n) { static int (*p)[n]; (void)p; }
