/* expect: unsupported.alignof-expr at 6:16 */
/* GCC folds *(long *)&a to a (16) only if the cast names a's type with the
   typedef names of its declaration (`typedef long L; L a` would give 8),
   which the AST records only in part (#356). */
extern long a __attribute__((aligned(16)));
int x = sizeof(__alignof__(*(long *)&a));
