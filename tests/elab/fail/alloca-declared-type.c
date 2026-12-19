/* expect: unsupported.builtin */
/* GCC compiles a call of alloca declared with another type as its builtin
   or as a call of an external alloca, which glibc does not define (#365). */
char *alloca(unsigned long);
int f(void) { char *p = alloca(16); return p[0]; }
