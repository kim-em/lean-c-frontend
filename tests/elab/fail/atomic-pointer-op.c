/* expect: unsupported.atomic-pointer-op */
int *p;
void f(void) { __atomic_fetch_and(&p, 1, __ATOMIC_SEQ_CST); }
