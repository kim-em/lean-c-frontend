/* expect: expr.offsetof-bounds ub at 4:49 */
/* #336: as offsetof-bounds-past.c, through the builtin itself. */
struct s { int a[2]; int b; };
unsigned long o = __builtin_offsetof(struct s, a[3]);
