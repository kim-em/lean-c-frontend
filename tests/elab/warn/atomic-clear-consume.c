/* expect: atomic.clear-consume gcc-c */
/* gcc: invalid memory model */
/* `atomic_flag_clear_explicit` allows memory_order_consume (C11
   7.17.8.2p2), and GCC's <stdatomic.h> maps it to `__atomic_clear`, which
   GCC accepts with a warning and does with seq_cst (#149). */
#include <stdatomic.h>
atomic_flag f = ATOMIC_FLAG_INIT;
_Bool b;
void g(void) { atomic_flag_clear_explicit(&f, memory_order_consume); __atomic_clear(&b, 1); }
