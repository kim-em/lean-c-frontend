/* expect: unsupported.atomic-param-bound count 4 */
/* A definition evaluates its parameters' size expressions on entry, before
   its function exists: an atomic operation there that needs a temporary
   object (a libatomic call: an order known only at run time, an object
   that is not lock-free; a __sync compare-and-swap) is not supported. It
   used to be lowered as at file scope, so that the order's decrement was
   lost (#62 review). Lock-free operations with constant orders, which need
   none, are accepted (tests/interp/progs/atomic_param_bounds_lockfree.c). */
int order = 5;
long a = 3;
__extension__ _Atomic __int128 big = 2;
int f(int b[__atomic_load_n(&a, order--)]) { return (int)sizeof b; }
int g(int n, int (*b)[big]) { return n + (int)sizeof *b; }
int h(int (*b)[__sync_val_compare_and_swap(&a, 3, 4)]) { return (int)sizeof *b; }
int k(int (*b)[big += 1]) { return (int)sizeof *b; }
