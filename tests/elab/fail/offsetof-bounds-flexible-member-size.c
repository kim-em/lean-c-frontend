/* expect: expr.offsetof-bounds ub at 7:19 */
/* #336: the offset must fit in size_t after the member that follows the
   last subscript too: fl[4611686018427387903] is at SIZE_MAX - 1, and its
   b 3 bytes further. */
#include <stddef.h>
struct t { short k; struct { char a[3]; char b; } fl[]; };
unsigned long o = offsetof(struct t, fl[4611686018427387903UL].b);
