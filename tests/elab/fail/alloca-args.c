/* expect: expr.builtin-args */
/* __builtin_alloca takes one argument (#365). */
void *f(unsigned long n) { return __builtin_alloca(n, n); }
