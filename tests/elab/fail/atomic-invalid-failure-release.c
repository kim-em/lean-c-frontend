/* expect: atomic.invalid-order gcc=-Werror=invalid-memory-model */
int x, e;
int f(void) { return __atomic_compare_exchange_n(&x, &e, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELEASE); }
