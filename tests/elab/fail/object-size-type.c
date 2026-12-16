/* expect: expr.builtin-args */
int f(char *p) { return __builtin_object_size(p, 4); }
