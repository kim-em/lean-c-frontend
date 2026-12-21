/* expect: unsupported.builtin-expect at 5:52 */
/* A hint with side effects, of a value GCC folds to a constant although it
   is not an integer constant expression (j * 0): GCC then drops the hint,
   so whether it is evaluated is GCC's folding's (#400). */
long k, j; long f(void) { long r = __builtin_expect(j * 0, k++); return r + k; }
