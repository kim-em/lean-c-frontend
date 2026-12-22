/* expect: unsupported.stmt-expr-lvalue-erased-vm at 6:46 */
/* A statement expression that GCC folds to the lvalue of a `register`
   object past a `sizeof` of a variably modified type that is not
   evaluated, assigned: the frontend keeps it as a value, which keeps the
   marked node, so the assignment is refused (#447). */
int f(void) { int n = 0; register int r = 1; ({ (sizeof(int (*)[++n]), r); }) = 2; return r + n; }
