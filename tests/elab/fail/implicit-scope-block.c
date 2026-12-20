/* expect: expr.undeclared -fpermissive gcc=-fpermissive at 5:33 */
/* An implicit declaration is in the block it is made in only, as in GCC
   14: after it, h is undeclared but as the callee of a call written alone
   (#398; warn/implicit-redeclared-in-scope.c). */
int k(void) { { h(1); } return (h)(1); }
