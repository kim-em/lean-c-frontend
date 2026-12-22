/* expect: unsupported.builtin-redeclaration */
/* An alias with external linkage of a builtin's name defines it, after a
   call of the builtin (#477): GCC 14 calls the builtin at -O0 and the
   alias's target at -O2. */
int g(unsigned v) { return __builtin_popcount(v); }
int f(unsigned x) { return 23; }
int __builtin_popcount(unsigned) __attribute__((alias("f")));
