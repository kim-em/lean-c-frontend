/* expect: decl.conflicting-types */
/* The old-style definition takes a double; the prototype passes an int. */
int f(int);
int f(x) double x; { return 0; }
