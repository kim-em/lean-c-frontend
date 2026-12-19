/* expect: profile.nested-tag-body at 4:57 count 1 */
/* #344: an unselected association's declarations are rolled back. */
enum { N = 1 };
int f(void) { (void)_Generic(0, int: 0, default: sizeof(enum { N = 2 })); int y = N; return y; }
