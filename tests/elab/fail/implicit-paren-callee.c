/* expect: expr.undeclared -fpermissive at 4:23 */
/* An implicit declaration is of an identifier called as written, `g(1)`,
   not `(g)(1)` (C90 6.3.2.2, as GCC 14 with -fpermissive; #398). */
int k(void) { return (g)(1); }
