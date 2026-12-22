/* expect: unsupported.builtin-expect at 4:50 */
/* A value that is itself __builtin_expect, whose hint GCC 14 evaluates
   only once of the two (#400). */
long k, j; long f(void) { return __builtin_expect(__builtin_expect(j, k++), k++) + k; }
