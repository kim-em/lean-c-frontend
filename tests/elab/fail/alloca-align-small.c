/* expect: expr.builtin-args */
/* Below 8 bits (#365). */
void *f(unsigned long n) { return __builtin_alloca_with_align(n, 4); }
