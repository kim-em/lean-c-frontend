/* expect: attr.section-not-allowed at 3:28 */
/* GCC rejects `section` on a parameter, after its declarator... */
int f(int x __attribute__((section("foo"))));
