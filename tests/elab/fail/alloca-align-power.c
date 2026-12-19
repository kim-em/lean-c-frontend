/* expect: expr.builtin-args at 3:66 */
/* The alignment of __builtin_alloca_with_align is a power of 2 from 8 to 2^31 bits (#365). */
void *f(unsigned long n) { return __builtin_alloca_with_align(n, 12); }
