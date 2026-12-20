/* expect: decl.conflicting-types */
/* GCC 14 keeps the parameters of an old-style definition of the name of its
   built-in abs with another return type (#389). */
unsigned abs() { return 0; }
unsigned abs(int);
