/* expect: expr.offsetof-bounds ub at 5:19 */
/* #336: n[2].b designates a member of the element one past the end. */
#include <stddef.h>
struct s { struct { int b[3]; } n[2]; int t; };
unsigned long o = offsetof(struct s, n[2].b);
