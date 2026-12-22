/* expect: expr.type count 1 */
/* GCC 14 does not convert an array to a pointer in `assume`'s argument:
   "used array that cannot be converted to pointer where scalar is
   required" (#520). */
int f(int x) { int a[3] = {0}; __attribute__((assume(a))); return x + a[0]; }
