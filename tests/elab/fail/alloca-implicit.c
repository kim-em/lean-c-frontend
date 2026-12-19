/* expect: decl.implicit-function */
/* Without a declaration, a call of alloca is an implicit declaration, an
   error in GCC 14 in the GNU dialects too (#365). */
int f(void) { char *p = alloca(16); return p[0]; }
