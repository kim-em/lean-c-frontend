/* expect: unsupported.builtin */
/* Without a prototype, a call with two arguments: GCC compiles it as a call
   of an external alloca, which glibc does not define (#365). */
void *alloca();
int f(void) { char *p = alloca(16, 2); return p[0]; }
