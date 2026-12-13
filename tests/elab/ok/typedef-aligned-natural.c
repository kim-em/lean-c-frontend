/* aligned on a typedef, at the type's own alignment, changes nothing: Linux's
   <linux/types.h> declares __s128 so once __SIZEOF_INT128__ is defined. */
__extension__ typedef __int128 s128 __attribute__((aligned(16)));
typedef long l8 __attribute__((aligned(8))), l8b;
_Static_assert(_Alignof(s128) == 16, "");
s128 x;
l8b y;
