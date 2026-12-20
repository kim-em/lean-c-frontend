/* expect: expr.call -std=c17 */
/* A call of an object declared in a block that has ended: GCC 14 calls
   through it (tests/elab/ok/block-object-call.c), and an int is not a
   function (#398). */
void a(void) { extern int h; }
int k(void) { return h(1); }
