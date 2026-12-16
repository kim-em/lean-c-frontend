/* expect: expr.builtin-args */
_Bool b;
int f(void) { return __builtin_mul_overflow_p(1, 2, b); }
