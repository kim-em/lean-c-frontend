/* expect: atomic.invalid-order gcc=-Werror=invalid-memory-model */
char flag;
void f(void) { __atomic_clear(&flag, __ATOMIC_ACQUIRE); }
