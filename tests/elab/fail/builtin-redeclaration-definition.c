/* expect: unsupported.builtin-redeclaration at 6:5 */
/* A definition with external linkage of a builtin's name, after a call of
   the builtin (#477): GCC 14 calls the builtin at -O0 and the definition
   at -O2. */
int f(unsigned v) { return __builtin_popcount(v); }
int __builtin_popcount(unsigned x) { return 77; }
