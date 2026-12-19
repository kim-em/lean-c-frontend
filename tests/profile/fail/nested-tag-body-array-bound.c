/* expect: profile.nested-tag-body at 4:41 count 1 */
/* #347: array dimensions are elaborated right to left. */
enum { N = 1 };
int f(void) { return sizeof(char[sizeof(enum { N = 2 })][N]); }
