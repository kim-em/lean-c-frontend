/* expect: decl.alias-undefined -std=gnu17 gcc-c */
extern int a __attribute__((alias("nope")));
