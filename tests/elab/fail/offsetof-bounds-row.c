/* expect: expr.offsetof-bounds ub at 6:19 */
/* #336: m[0][5] is past the end of the row m[0] (C11 6.5.6p8), though
   within m. */
#include <stddef.h>
struct s { int m[2][3]; };
unsigned long o = offsetof(struct s, m[0][5]);
