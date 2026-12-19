/* expect: profile.nested-tag-body at 4:43 count 1 */
/* #344: association type names are elaborated before the expressions. */
enum { N = 1 };
int f(void) { int y = _Generic(0, int: N, enum { N = 2 }: 3); return y; }
