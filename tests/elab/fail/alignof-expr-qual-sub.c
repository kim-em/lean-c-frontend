/* expect: unsupported.alignof-expr at 7:32 */
/* A conversion over an addition to a pointer whose value GCC 14 converts
   (`long *restrict rp`: `*(char *)(rp + 1)` is 1), in a run with a
   subscript, which does not convert it (`*(char *)&rp[1]` is 8), which
   the frontend does not follow: `*(char *)(&rp[1] + 1)` is 8 (#462). */
long *restrict rp;
unsigned long g(void) { return __alignof__(*(char *)(&rp[1] + 1)); }
