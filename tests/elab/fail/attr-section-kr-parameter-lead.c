/* expect: attr.section-not-allowed at 3:35 */
/* `section` before a later declarator of a K&R parameter declaration. */
int f(x, y) int y, __attribute__((section("foo"))) x; { return x + y; }
