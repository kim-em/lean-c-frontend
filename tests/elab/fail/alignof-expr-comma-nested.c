/* expect: unsupported.alignof-expr at 6:32 */
/* A comma expression in the right operand of a comma expression under a
   conversion, which GCC 14 does not look through as through one:
   `*(short *)(0, (0, p))` is 2 for `long *p`, `*(short *)(0, p)` 8 (#462). */
long *p;
unsigned long g(void) { return __alignof__(*(short *)(0, (0, p))); }
