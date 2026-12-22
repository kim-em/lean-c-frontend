/* expect: expr.offsetof-bounds ub at 6:19 */
/* #336: &t.a[7], with `static struct s t;`, is no address constant (C11
   7.19p3, 6.5.6p8), so the behaviour is undefined; GCC folds it to 28. */
#include <stddef.h>
struct s { int a[2]; };
unsigned long o = offsetof(struct s, a[7]);
