/* expect: atomic.invalid-order gcc=-Werror=invalid-memory-model */
int x;
int f(void) { return __atomic_load_n(&x, __ATOMIC_RELEASE); }
