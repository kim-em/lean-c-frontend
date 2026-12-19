/* expect: cpp.line count 1 */
/* A universal character name in a #line file name must be valid (C11
   6.4.3p2), as GCC requires (lean-c-frontend#345). */
#line 10 "a\u0041.c"
int x;
