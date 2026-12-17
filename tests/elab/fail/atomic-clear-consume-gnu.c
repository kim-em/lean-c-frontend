/* expect: atomic.invalid-order gcc=-Werror=invalid-memory-model */
/* `consume` is not an order of the GNU `__atomic_clear` on a `_Bool` or
   `char` object: only the standard `atomic_flag_clear_explicit`, on an
   `atomic_flag`, allows it (#149). */
_Bool b;
void f(void) { __atomic_clear(&b, __ATOMIC_CONSUME); }
