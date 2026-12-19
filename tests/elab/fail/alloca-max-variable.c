/* expect: expr.builtin-args */
/* The maximum size must be an integer constant (#365). */
void *f(unsigned long n, unsigned long m) { return __builtin_alloca_with_align_and_max(n, 64, m); }
