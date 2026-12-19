/* expect: expr.offsetof-bounds ub at 6:19 */
/* #336: a negative subscript points before the array, even when the
   offset it gives is not negative. */
#include <stddef.h>
struct s { int k; int a[2]; };
unsigned long o = offsetof(struct s, a[-1]);
