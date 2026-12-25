/* expect: init.not-constant */
/* A difference of two operands (#638) is folded only when they are the
   same: two members of an object are not (GCC: not constant). */
struct S { int x, y; } s;
int q = s.x - s.y;
