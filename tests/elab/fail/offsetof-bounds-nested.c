/* expect: expr.offsetof-bounds ub at 6:19 */
/* #336: each subscript of a nested designator stays within its own array:
   b[4] is past the end of n[1].b, though within the structure. */
#include <stddef.h>
struct s { struct { int b[3]; } n[2]; int t; };
unsigned long o = offsetof(struct s, n[0].b[4]);
