/* expect: unsupported.builtin-expect at 4:52 */
/* A value that is __builtin_expect with a hint without side effects, which
   GCC 14 folds, leaving the outer hint unevaluated (Codex review, #400). */
long k, j; long f(void) { long r = __builtin_expect(__builtin_expect(j, 0), k++); return r + k; }
