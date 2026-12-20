/* expect: decl.conflicting-types */
/* GCC 14 keeps the parameters of a static old-style definition of the
   name of its built-in abs (#389). */
static int abs() { return 0; }
static int abs(int);
