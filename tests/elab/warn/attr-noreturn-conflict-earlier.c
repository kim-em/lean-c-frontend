/* expect: attr.ignored */
/* gcc: ignoring attribute 'noreturn' because it conflicts with attribute 'alloc_size' */
/* alloc_size on an earlier declaration: GCC ignores noreturn (#379). */
void *g(int) __attribute__((alloc_size(1)));
void *g(int) __attribute__((noreturn));
