/* expect: attr.ignored */
/* gcc: ignoring attribute 'noreturn' because it conflicts with attribute 'pure' */
/* pure first: GCC ignores noreturn (#379). */
int g(void) __attribute__((pure, noreturn));
