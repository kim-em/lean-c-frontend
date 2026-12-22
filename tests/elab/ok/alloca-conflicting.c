/* alloca declared with a type GCC does not take as its builtin's (it warns
   that the type conflicts with the builtin's): an ordinary function, its
   calls ordinary calls, in the GNU dialects too, as in GCC (#365). */
void *alloca(unsigned int);
int f(void) { char *p = alloca(16); return p[0]; }
