/* expect: unsupported.attribute */
/* GCC 14 gives p the composite type D *, and honours it for the store
   before the redeclaration too, which the AST has typed as a double. */
typedef double D __attribute__((may_alias));
extern double *p;
void w(void) { *p = 1; }
extern D *p;
