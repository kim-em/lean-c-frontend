/* expect: decl.conflicting-types */
/* A prototype after an old-style definition must agree with it too. */
int f(x) double x; { return 0; }
int f(int);
