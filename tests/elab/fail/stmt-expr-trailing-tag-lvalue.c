/* expect: expr.not-lvalue */
/* A statement expression whose value is followed by a declaration of a tag
   has the value, but is not an lvalue (GCC: "lvalue required"), whereas one
   followed by a declaration that declares nothing is (`({ x; int; }) = 1`,
   #447). */
void f(void) { int x; __extension__ ({ x; struct Q; }) = 1; }
