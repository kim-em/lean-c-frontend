/* expect: atomic.invalid-order gcc=-Werror=invalid-memory-model */
#include <stdatomic.h>
atomic_int x;
void f(void) { atomic_store_explicit(&x, 1, memory_order_acquire); }
