/* expect: atomic.clear-consume gcc-c */
/* gcc: invalid memory model */
/* `atomic_flag_clear_explicit` allows memory_order_consume (C11
   7.17.8.2p2), and GCC's <stdatomic.h> maps it to `__atomic_clear`, which
   GCC accepts with a warning and does with seq_cst (#149). The GNU
   builtin on a `_Bool` or `char` object does not allow it
   (fail/atomic-clear-consume-gnu.c). */
#include <stdatomic.h>
atomic_flag f = ATOMIC_FLAG_INIT;
void g(void) { atomic_flag_clear_explicit(&f, memory_order_consume); }
