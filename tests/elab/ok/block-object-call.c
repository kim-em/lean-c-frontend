/* lean-cfront: -std=c17 */
/* A call of an identifier whose only declaration, an object with linkage,
   is in a block that has ended (C11 6.2.1p4): GCC 14 calls through that
   object, with its type, the composite of its declarations, without a
   diagnostic (black-box tests, #398). The name is still undeclared
   elsewhere (tests/elab/fail/block-object-sizeof.c). */
void declare(void) { extern int (*fp)(int); }
void declare2(void) { extern int (*fp)(); }
int call(void) { return fp(1) + fp(2); }
static int inc(int x) { return x + 1; }
int (*fp)(int) = inc;

void declare_a(void) { extern int (*_Atomic ap)(long); }
int call_a(void) { return ap(3); }
