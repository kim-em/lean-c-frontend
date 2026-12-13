/* expect: decl.alias-cycle count 2 gcc-c */
extern int a __attribute__((alias("b")));
extern int b __attribute__((alias("a")));
