/* expect: profile.alloca at 3:62 */
/* __builtin_alloca_with_align and __builtin_alloca_with_align_and_max (#365). */
void *f(unsigned long n) { return __builtin_alloca_with_align(n, 128); }
void *g(unsigned long n) { return __builtin_alloca_with_align_and_max(n, 128, 64); }
