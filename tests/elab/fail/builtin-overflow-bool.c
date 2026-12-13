/* expect: expr.builtin-args */
_Bool f(int a, int b) { _Bool r; return __builtin_add_overflow(a, b, &r); }
