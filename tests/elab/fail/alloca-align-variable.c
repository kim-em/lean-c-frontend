/* expect: expr.builtin-args */
/* The alignment must be an integer constant (#365). */
void *f(unsigned long n, unsigned long a) { return __builtin_alloca_with_align(n, a); }
