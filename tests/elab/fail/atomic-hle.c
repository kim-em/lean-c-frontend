/* expect: unsupported.atomic-hle */
int x;
void f(void) { __atomic_store_n(&x, 1, 65536 | __ATOMIC_SEQ_CST); }
