/* expect: attr.section-not-allowed at 3:26 */
/* ... and before it. */
int f(int __attribute__((section("foo"))) x);
