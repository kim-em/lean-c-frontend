/* expect: expr.builtin-args */
/* GCC: "too few arguments to function '__builtin_memset'". */
void f(char *p) { __builtin_memset(p, 0); }
