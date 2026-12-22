/* expect: expr.offsetof-bounds ub at 6:19 */
/* #336: a flexible array member has no upper bound in offsetof, but a
   negative subscript is still before it. */
#include <stddef.h>
struct s { int k; int fl[]; };
unsigned long o = offsetof(struct s, fl[-1]);
