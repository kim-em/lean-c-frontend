/* expect: decl.builtin-mismatch */
/* gcc: number of arguments doesn't match built-in prototype */
/* An old-style definition of GCC's built-in abs, its first declaration,
   with another number of parameters: GCC 14 warns, and forgets its
   parameters, so that a later prototype need not agree with them (#389). */
int abs() { return 0; }
int abs(int);
