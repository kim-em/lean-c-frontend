/* expect: expr.builtin-args at 3:66 */
/* A floating alignment outside the range of size_t (#365). */
void *f(unsigned long n) { return __builtin_alloca_with_align(n, -1.0); }
