/* expect: attr.section-not-allowed at 3:22 */
/* `section` on a parameter of a function definition. */
int f(__attribute__((section("foo"))) int x) { return x; }
