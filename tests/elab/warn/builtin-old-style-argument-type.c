/* expect: decl.builtin-mismatch */
/* gcc: argument 'x' doesn't match built-in prototype */
/* A parameter of an old-style definition of GCC's built-in abs whose
   promoted type is not the built-in's: GCC 14 warns, and forgets the
   parameters (#389). */
int abs(x) unsigned x; { return (int)x; }
int abs(long);
