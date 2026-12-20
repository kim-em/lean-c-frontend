/* expect: expr.addr-bitfield */
/* The lvalue that a statement expression is can be a bit-field, whose
   address cannot be taken (#392, as in GCC). */
struct B { int f : 3; };
int *g(struct B *b) { return &__extension__ ({ b->f; }); }
