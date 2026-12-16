/* expect: attr.section-not-allowed at 3:33 */
/* GCC rejects `section` on a member. */
struct s { int m __attribute__((section("x"))); };
