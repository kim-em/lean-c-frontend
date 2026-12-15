/* What --reject=mode, --reject=machine-constraint and --reject=libc-builtin
   accept: modes that give the type they apply to, the generic constraint
   letters (r, m, i, n and matching digits), __builtin_memcpy, and the libc
   functions called by their own names. */
int si __attribute__((__mode__(__SI__)));
long di __attribute__((__mode__(__DI__)));
float sf __attribute__((__mode__(__SF__)));
signed char qi __attribute__((__mode__(__QI__)));
unsigned long strlen(const char *);
int f(int x, const char *s, void *d) {
  int y;
  __asm__ ("" : "=r"(y) : "rmi"(x), "n"(1), "0"(x));
  __asm__ ("" : "+m"(y));
  __builtin_memcpy(d, s, 4);
  return y + (int)strlen(s);
}
