/* expect: expr.va-arg-pack at 4:60 gcc-c */
/* A later declaration makes the C99 inline definition an external one,
   which GCC emits and rejects. */
inline int f(int a, ...) { return __builtin_va_arg_pack_len(); }
extern int f(int, ...);
