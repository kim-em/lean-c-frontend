/* expect: expr.builtin-args */
int x;
void f(void) { __atomic_store_n(&x, 1, 5, 6); }
