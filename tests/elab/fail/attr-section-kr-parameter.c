/* expect: attr.section-not-allowed at 3:31 */
/* `section` on a K&R parameter. */
int f(x) int x __attribute__((section("foo"))); { return x; }
