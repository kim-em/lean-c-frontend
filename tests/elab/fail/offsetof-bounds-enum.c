/* expect: expr.offsetof-bounds ub at 5:17 */
/* #336: also in an integer constant expression. */
#include <stddef.h>
struct s { char c[4]; };
enum { E = (int)offsetof(struct s, c[5]) };
