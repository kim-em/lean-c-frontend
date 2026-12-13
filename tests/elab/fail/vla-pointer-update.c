/* expect: unsupported.vla-pointer-update */
void f(int n) { int (*p[2])[n]; p[0] = 0; p[0]++; }
