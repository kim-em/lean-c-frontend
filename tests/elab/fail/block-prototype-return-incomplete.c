/* expect: expr.sizeof-incomplete -std=c17 */
/* The array bound of a block-scope declaration's return type is not
   visible after its block (C11 6.2.7p4, #398). */
void a(void) { extern int (*r(void))[3]; }
int (*r(void))[];
int k(void) { return sizeof *r(); }
