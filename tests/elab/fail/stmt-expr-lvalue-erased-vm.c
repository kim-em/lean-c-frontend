/* expect: unsupported.stmt-expr-lvalue-erased-vm at 6:72 */
/* A statement expression that GCC folds to the lvalue of a `register`
   object past a `sizeof` of a variably modified type that is not
   evaluated: the value would keep the marked node as `*(({ (void) m; }),
   &r)`, which a `register` object cannot be (#447). */
int f(void) { int n = 0; register int r = 1; ({ (sizeof(int (*)[++n]), r); }) = 2; return r + n; }
