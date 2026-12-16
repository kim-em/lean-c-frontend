/* expect: expr.va-arg-pack gcc-c */
int f(int a, ...) { return __builtin_va_arg_pack(); }
