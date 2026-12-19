/* expect: profile.nested-tag-body at 4:32 count 1 */
/* #347: a body in the second dimension is declared before the first's N. */
enum { N = 1 };
int f(void) { char a[N][sizeof(enum { N = 3 })]; return sizeof a * 10 + N; }
