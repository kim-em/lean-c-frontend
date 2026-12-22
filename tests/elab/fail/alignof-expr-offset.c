/* expect: unsupported.alignof-expr at 6:50 */
/* An offset that is not an integer constant expression: GCC 14 folds
   i & 0 to 0, so that the indirection is a (16), but not 0 * i (8); the
   frontend does not follow its folding (#356). */
extern long a __attribute__((aligned(16)));
unsigned long f(int i) { return __alignof__(a) + __alignof__(*(&a + (i & 0))); }
