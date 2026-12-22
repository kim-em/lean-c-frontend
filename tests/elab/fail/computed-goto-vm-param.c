/* expect: unsupported.computed-goto */
#pragma GCC diagnostic ignored "-Wpedantic"
int f(int n, int (*a)[n]) { goto *&&L; L: return a[0][0]; }
