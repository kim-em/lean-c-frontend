/* expect: decl.implicit-function -std=c17 */
/* The same in the ISO dialects (#365). */
int f(void) { char *p = alloca(16); return p[0]; }
