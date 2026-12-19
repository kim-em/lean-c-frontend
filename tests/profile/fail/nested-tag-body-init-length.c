/* expect: profile.nested-tag-body plain=init.designator at 4:41 */
/* #347: the length of a[] is found before its initialiser declares N. */
enum { N = 1 };
int f(void) { static int a[] = { sizeof(enum { N = 2 }), [N] = 9 }; return sizeof a / sizeof a[0]; }
