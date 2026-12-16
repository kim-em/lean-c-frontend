/* expect: expr.builtin-args */
enum E { A }; enum E e;
int f(void) { return __builtin_add_overflow_p(1, 2, e); }
