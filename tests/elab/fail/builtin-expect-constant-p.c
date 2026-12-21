/* expect: unsupported.builtin-expect at 4:52 */
/* __builtin_constant_p, which GCC folds to 0 at -O0 and to 1 for a
   constant it propagates at -O2: the hint's evaluation differs (#400). */
long k, j; long f(void) { long r = __builtin_expect(__builtin_constant_p(j), k++); return r + k; }
