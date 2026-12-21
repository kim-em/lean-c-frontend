/* expect: unsupported.alignof-expr at 7:32 */
/* A conversion over an addition to a pointer converted from an addition
   with an offset that is not a constant, which GCC 14 merges into it:
   `*(char *)(long *)((char *)(p + i) + 1)` is 8 for `long *p` (#462). */
long *p;
int i;
unsigned long g(void) { return __alignof__(*(char *)(long *)((char *)(p + i) + 1)); }
