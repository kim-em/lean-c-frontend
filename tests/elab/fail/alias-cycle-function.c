/* expect: decl.alias-cycle count 2 gcc-c */
void a(void) __attribute__((alias("b")));
void b(void) __attribute__((alias("a")));
