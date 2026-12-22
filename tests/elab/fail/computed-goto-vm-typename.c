/* expect: unsupported.computed-goto */
#pragma GCC diagnostic ignored "-Wpedantic"
int f(int n) { (void)sizeof(int[n]); goto *&&L; L: return 0; }
