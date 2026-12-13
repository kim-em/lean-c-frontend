/* expect: atomic.operand-type */
struct S { char c[3]; } s;
void f(void) { __atomic_load_n(&s, __ATOMIC_SEQ_CST); }
