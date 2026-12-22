/* expect: expr.offsetof-bounds -std=gnu17 ub at 6:19 */
/* #336: a zero-length array that is not the last member of the structure
   is no flexible array: only z[0], one past its end, is within it. */
#include <stddef.h>
struct s { int z[0]; int k; };
unsigned long o = offsetof(struct s, z[1]);
