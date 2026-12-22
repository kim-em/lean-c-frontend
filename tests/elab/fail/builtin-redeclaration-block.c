/* expect: unsupported.builtin-redeclaration */
/* Also for a block-scope declaration (#477). */
int f(unsigned v) { int __builtin_popcount(unsigned); return __builtin_popcount(v); }
