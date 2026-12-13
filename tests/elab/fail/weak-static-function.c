/* expect: decl.weak-internal -std=gnu17 */
static void g(void) __attribute__((weak));
static void g(void) {}
