/* expect: unsupported.alignof-expr at 8:32 */
/* An addition to an assignment of a constant that GCC 14 merges with one
   across a conversion, which cancel: `*(char *)((char *)((p = &x) + 1) -
   8)` is 8 for `long *p`, where `*(char *)(p = &x)` and `*(char *)((p =
   &x) + 1 - 1)` are 1, by rules the frontend does not follow (#462). */
long x;
long *p;
unsigned long g(void) { return __alignof__(*(char *)((char *)((p = &x) + 1) - 8)); }
