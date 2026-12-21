/* expect: unsupported.alignof-expr at 7:22 */
/* An addition to a pointer converted to another pointer type, which GCC 14
   folds by rules the frontend does not model: for `long *p`, `*(char
   *)((short *)p + 4)` and `*(char *)(0, (short *)p + 4)` are 1, `*(char
   *)((short *)(p + i) + 1)` is 8 (#447 review). */
long *p;
int g(void) { return __alignof__(*(char *)(0, (short *)p + 4)); }
