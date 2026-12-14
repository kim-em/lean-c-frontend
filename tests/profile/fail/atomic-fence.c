/* expect: profile.atomics at 2:37 */
void f(void) { __atomic_thread_fence(__ATOMIC_SEQ_CST); }
