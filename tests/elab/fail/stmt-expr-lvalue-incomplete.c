/* expect: expr.incomplete */
/* The last expression statement of a statement expression has a complete
   type, even when the statement expression is its lvalue (#392, as in
   GCC). */
struct S;
void *f(struct S *p) { return &__extension__ ({ *p; }); }
