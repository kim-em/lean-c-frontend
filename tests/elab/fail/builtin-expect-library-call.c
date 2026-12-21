/* expect: unsupported.builtin-expect at 4:61 */
/* A call of one of GCC's built-in functions with a constant argument,
   which GCC folds (abs (-3) is 3), dropping the hint (#400). */
int abs(int); long k; long f(void) { return __builtin_expect(abs(-3), k++) + k; }
