/* expect: expr.offsetof-bounds -std=gnu17 ub at 6:19 */
/* #336: an alternative of a union keeps a zero-length array trailing only
   when the union itself ends the structure: here j follows it. */
#include <stddef.h>
struct s { union { struct { int n; char z[0]; } inner; int i; } u; int j; };
unsigned long o = offsetof(struct s, u.inner.z[1]);
