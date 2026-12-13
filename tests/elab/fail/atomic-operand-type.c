/* expect: atomic.operand-type */
float x;
void f(void) { __atomic_fetch_add(&x, 1, __ATOMIC_SEQ_CST); }
