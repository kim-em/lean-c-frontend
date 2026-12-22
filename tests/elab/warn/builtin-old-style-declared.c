/* expect: decl.builtin-mismatch */
/* gcc: number of arguments doesn't match built-in prototype */
/* After a declaration without a prototype, GCC 14 still warns about an
   old-style definition of its built-in abs (#389). */
int abs();
int abs() { return 0; }
