/* expect: unsupported.builtin */
/* The parameter must be size_t (#365). */
void *alloca(unsigned int);
int f(void) { char *p = alloca(16); return p[0]; }
