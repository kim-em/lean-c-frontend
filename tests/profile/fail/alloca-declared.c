/* expect: profile.alloca at 5:16 */
/* In a GNU dialect, a call of alloca declared as GCC's builtin (#365). */
void *alloca(unsigned long);
char *f(unsigned long n) {
  return alloca(n);
}
