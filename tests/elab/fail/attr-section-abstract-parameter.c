/* expect: attr.section-not-allowed at 3:35 */
/* `section` after an abstract parameter declarator. */
int f(int (*)(int) __attribute__((section("foo"))));
