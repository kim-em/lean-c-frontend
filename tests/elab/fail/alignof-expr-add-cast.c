/* expect: unsupported.alignof-expr at 8:32 */
/* An addition to a pointer converted from an addition with an offset that
   is not a constant, under a comma expression and a conversion, which
   GCC 14 merges: `*(char *)(0, (short *)(p + i) + 1)` is 8 for `long *p`,
   where `*(char *)(0, (short *)p + 4)` is 1 (#447 review, #462). */
long *p;
int i;
unsigned long g(void) { return __alignof__(*(char *)(0, (short *)(p + i) + 1)); }
