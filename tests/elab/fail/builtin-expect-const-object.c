/* expect: unsupported.builtin-expect at 4:65 */
/* The value of a const object, which GCC folds with optimisation and not
   without it, so that the hint is evaluated at -O0 only (#400). */
long k; long f(void) { const long c = 2; return __builtin_expect(c, k++) + k; }
