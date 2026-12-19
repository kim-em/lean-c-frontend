/* expect: profile.nested-tag-body at 4:49 count 1 */
/* #344: the argument of __builtin_constant_p is rolled back. */
enum { N = 1 };
int f(void) { (void)__builtin_constant_p(sizeof(enum { N = 3 })); int y = N; return y; }
