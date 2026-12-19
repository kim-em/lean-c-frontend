/* expect: expr.offsetof-bounds ub at 6:19 */
/* #336: the offset of a flexible array member's element must fit in
   size_t: GCC wraps this one to 0. */
#include <stddef.h>
struct s { int k; int fl[]; };
unsigned long o = offsetof(struct s, fl[4611686018427387903UL]);
