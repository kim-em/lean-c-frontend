/* expect: expr.offsetof-bounds ub at 5:19 */
/* #336: a negative subscript of an inner array. */
#include <stddef.h>
struct s { struct { int b[3]; } n[2]; };
unsigned long o = offsetof(struct s, n[1].b[-1]);
