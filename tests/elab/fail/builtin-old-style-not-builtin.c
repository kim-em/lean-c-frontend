/* expect: decl.conflicting-types */
/* getchar is not one of GCC 14's built-in functions: the parameters of its
   old-style definition are kept (#389). */
int getchar() { return 0; }
int getchar(int);
