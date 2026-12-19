/* expect: profile.nested-tag-body at 4:47 count 1 */
/* #347: a compound literal's type is rolled back under __typeof__. */
enum { N = 1 };
int f(void) { int x = (__typeof__((int)sizeof(enum { N = 2 }))){3}; return x + N; }
