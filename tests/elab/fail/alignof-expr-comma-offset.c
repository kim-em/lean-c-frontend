/* expect: unsupported.alignof-expr at 8:10 */
/* An offset that is a comma expression, which GCC 14 moves out of the
   addition, `la + (i, 0)` is `(i, la + 0)`: `*(char *)(la + (i, 0))` is 8
   for an automatic array `la`, 1 for a static one (#462). */
int i;
unsigned long g(void) {
  long la[4];
  return __alignof__(*(char *)(la + (i, 0)));
}
