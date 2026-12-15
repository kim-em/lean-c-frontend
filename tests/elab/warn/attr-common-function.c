/* expect: attr.ignored */
/* gcc: 'common' attribute ignored */
/* `common` applies to objects only. */
int f(void) __attribute__((common));
