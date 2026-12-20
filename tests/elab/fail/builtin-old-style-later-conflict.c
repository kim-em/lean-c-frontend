/* expect: decl.conflicting-types */
/* After an old-style definition of GCC's built-in abs whose parameters GCC
   14 forgets, the later declarations must agree with each other (#389). */
int abs() { return 0; }
int abs(int);
int abs(long);
