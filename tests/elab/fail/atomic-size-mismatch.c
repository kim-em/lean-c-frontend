/* expect: atomic.size-mismatch */
int x;
long r;
void f(void) { __atomic_load(&x, &r, __ATOMIC_SEQ_CST); }
