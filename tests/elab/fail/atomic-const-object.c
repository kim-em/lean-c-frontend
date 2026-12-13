/* expect: atomic.const-object */
const int x;
void f(void) { __atomic_store_n(&x, 1, __ATOMIC_SEQ_CST); }
