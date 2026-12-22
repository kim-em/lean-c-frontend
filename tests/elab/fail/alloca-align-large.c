/* expect: expr.builtin-args */
/* Above 2^31 bits (#365). */
void *f(unsigned long n) { return __builtin_alloca_with_align(n, 4294967296); }
