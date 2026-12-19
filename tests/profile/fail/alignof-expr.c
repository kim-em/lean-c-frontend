/* expect: profile.alignof-expr plain=unsupported.alignof-expr at 5:19 */
/* __alignof__ of an indirection GCC folds to a through the cast only if
   the cast names a's type as its declaration does (#356). */
extern long a __attribute__((aligned(16)));
unsigned long n = __alignof__(*(long *)&a);
