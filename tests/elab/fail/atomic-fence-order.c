/* expect: unsupported.atomic-order */
void f(void) { __atomic_thread_fence(9); }
