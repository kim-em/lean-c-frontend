/* expect: unsupported.alignof-expr at 7:32 */
/* Constant additions merged across a conversion, which cancel part of the
   way: GCC 14 merges them from the bottom up, and what is left above the
   conversion stays there, `*(char *)((const long *)(p - 1) + 1 - 8)` is 1
   for `long *p` (#462). */
long *p;
unsigned long g(void) { return __alignof__(*(char *)((const long *)(p - 1) + 1 - 8)); }
