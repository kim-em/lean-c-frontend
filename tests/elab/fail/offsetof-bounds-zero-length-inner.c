/* expect: expr.offsetof-bounds -std=gnu17 ub at 6:19 */
/* #336: nor is a zero-length array that ends an inner structure but not
   the outer one. */
#include <stddef.h>
struct s { struct { int k; int z[0]; } in; int j; };
unsigned long o = offsetof(struct s, in.z[2]);
