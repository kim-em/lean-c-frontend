/* expect: unsupported.builtin */
/* GCC accepts it where it inlines every call (always_inline). */
static inline __attribute__((always_inline)) int f(int a, ...) { return __builtin_va_arg_pack_len(); }
int g(void) { return f(1, 2); }
