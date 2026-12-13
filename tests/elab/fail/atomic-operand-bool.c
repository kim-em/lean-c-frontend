/* expect: atomic.operand-type */
_Bool b;
void f(void) { __sync_fetch_and_add(&b, 1); }
