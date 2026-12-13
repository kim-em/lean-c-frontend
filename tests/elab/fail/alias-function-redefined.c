/* expect: decl.redefinition -std=gnu17 */
void g(void) {}
void f(void) __attribute__((alias("g")));
void f(void) {}
