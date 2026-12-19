/* expect: profile.alloca at 5:19 */
/* A call of (&alloca) or (*alloca), which GCC compiles as its builtin (#365). */
void *alloca(unsigned long);
char *f(unsigned long n) {
  return (&alloca)(n) + 0 * (long)(*alloca)(n);
}
