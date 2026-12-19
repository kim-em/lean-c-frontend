/* A program may test for the alloca builtins with __has_builtin, which is
   0 for them under --reject=alloca (#365). */
char *buffer(unsigned long n) {
#if __has_builtin(__builtin_alloca)
  return __builtin_alloca(n);
#else
  static char fallback[256];
  return n <= sizeof fallback ? fallback : 0;
#endif
}
