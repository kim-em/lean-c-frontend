/* expect: expr.offsetof-bounds ub at 6:19 */
/* #336: m[2] is one past the end of m, which only the last designator may
   reach: m[2][0] applies `*` to it (C11 6.5.6p8). */
#include <stddef.h>
struct s { int m[2][3]; int t; };
unsigned long o = offsetof(struct s, m[2][0]);
