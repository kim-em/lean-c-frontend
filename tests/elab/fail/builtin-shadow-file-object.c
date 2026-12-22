/* expect: expr.call */
/* A file-scope object hides the builtin of its name (#477). */
int __builtin_popcount = 3;
int f(unsigned v) { return __builtin_popcount(v); }
