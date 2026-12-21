/* expect: unsupported.alignof-expr at 8:32 */
/* An offset with a comma expression that GCC 14 does not move out of it
   (on the right of `+`): `*(char *)(long *)(&x + (1 + (i, 0)))` is 8 for a
   static `long x`, where `(&x + ((i, 0) + 1))` is 1 (#462). The frontend
   follows only the shapes that GCC moves it out of. */
long x;
int i;
unsigned long g(void) { return __alignof__(*(char *)(long *)(&x + (1 + (i, 0)))); }
