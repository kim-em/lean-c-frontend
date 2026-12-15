/* expect: decl.alias-common gcc-c */
/* An alias of a common symbol: GCC's assembler cannot equate it to one. */
int a __attribute__((common));
extern int b __attribute__((alias("a")));
