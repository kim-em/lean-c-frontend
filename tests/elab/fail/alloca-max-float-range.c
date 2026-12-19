/* expect: unsupported.builtin at 4:78 */
/* GCC accepts a floating maximum outside the range of size_t, with a value
   of its own (#365). */
void *f(unsigned long n) { return __builtin_alloca_with_align_and_max(n, 64, 1e30); }
