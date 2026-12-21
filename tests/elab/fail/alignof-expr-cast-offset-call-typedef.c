/* expect: unsupported.alignof-expr at 8:32 */
/* A conversion over an addition to a call whose declared result type is a
   typedef name: GCC 14 takes `LP` as another type than `long *`, which the
   frontend cannot tell from its type, so `*(char *)(long *)((char *)f () +
   1)` is 1, where it is 8 for `long *g (void)` (#462). */
typedef long *LP;
LP f(void);
unsigned long g(void) { return __alignof__(*(char *)(long *)((char *)f() + 1)); }
