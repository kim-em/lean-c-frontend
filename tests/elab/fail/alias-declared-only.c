/* expect: decl.alias-undefined -std=gnu17 gcc-c */
/* The target must be defined here, not just declared. */
extern int t;
extern int a __attribute__((alias("t")));
