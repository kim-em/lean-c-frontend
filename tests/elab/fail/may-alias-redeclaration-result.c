/* expect: unsupported.attribute */
/* As for an object: the call before the redeclaration has the earlier
   result type. */
typedef double D __attribute__((may_alias));
double *f(void);
void w(void) { *f() = 1; }
D *f(void);
