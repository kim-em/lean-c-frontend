/* offsetof subscripts within bounds (#336): up to one past the end, for
   the last designator only, of each array, and any nonnegative subscript
   of a flexible array member. */
#include <stddef.h>
struct s { int a[2]; struct { int b[3]; } n[2]; int m[2][3]; };
struct f { int k; int fl[]; };
_Static_assert(offsetof(struct s, a[0]) == 0, "");
_Static_assert(offsetof(struct s, a[2]) == 8, "one past the end");
_Static_assert(offsetof(struct s, n[1].b[3]) == 32, "one past an inner array");
_Static_assert(offsetof(struct s, n[2]) == 32, "one past an array of structures");
_Static_assert(offsetof(struct s, m[1][3]) == 56, "one past a row");
_Static_assert(offsetof(struct s, m[2]) == 56, "one past the rows");
_Static_assert(__builtin_offsetof(struct s, m[1][2]) == 52, "the builtin");
_Static_assert(offsetof(struct f, fl[0]) == 4, "");
_Static_assert(offsetof(struct f, fl[1000]) == 4004, "a flexible array member");
_Static_assert(offsetof(struct s, a[1u + 1]) == 8, "an unsigned subscript");
