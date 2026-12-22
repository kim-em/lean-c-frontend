/* expect: unsupported.alignof-expr at 9:10 */
/* A conversion over an addition to an assignment of a value the frontend
   cannot tell is an address constant: GCC 14 folds `a + i - i` to `a`, so
   `*(char *)(long *)((char *)(p = a + i - i) + 1)` is 1, where it is 8 for
   `p = q` (#462). */
long a[8], *p;
int i;
unsigned long g(void) {
  return __alignof__(*(char *)(long *)((char *)(p = a + i - i) + 1)); }
