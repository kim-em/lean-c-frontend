/* expect: unsupported.computed-goto at 6:3 count 2 */
#pragma GCC diagnostic ignored "-Wpedantic"
/* A computed goto in a function with a variable length array; the later
   error is still reported. */
int f(int n) { int a[n]; void *p = &&L;
  goto *p;
L: return a[0]; }
int g(void) { return undeclared; }
