/* expect: profile.alloca at 4:26 */
/* __builtin_alloca (#365). */
void *f(unsigned long n) {
  return __builtin_alloca(n);
}
