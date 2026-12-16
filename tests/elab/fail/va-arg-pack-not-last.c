/* expect: expr.va-arg-pack gcc-c */
int g(int, ...);
extern inline __attribute__((gnu_inline, always_inline)) int f(int a, ...) { return g(__builtin_va_arg_pack(), 1); }
int h(void) { return f(1, 2); }
