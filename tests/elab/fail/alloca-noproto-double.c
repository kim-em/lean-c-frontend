/* expect: unsupported.builtin */
/* Without a prototype, the argument must be an integer (#365). */
void *alloca();
int f(void) { char *p = alloca(16.5); return p[0]; }
