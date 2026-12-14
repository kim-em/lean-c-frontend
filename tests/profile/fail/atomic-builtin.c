/* expect: profile.atomics at 3:37 */
int x;
int f(void) { return __atomic_load_n(&x, __ATOMIC_SEQ_CST); }
