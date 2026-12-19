/* expect: profile.nested-tag-body at 5:39 count 1 also=atomics */
/* The memory order of __atomic_fetch_add is elaborated before the value. */
enum { M = __ATOMIC_RELAXED };
int x;
int f(void) { __atomic_fetch_add(&x, (enum { M = __ATOMIC_SEQ_CST }){1}, M); return M; }
