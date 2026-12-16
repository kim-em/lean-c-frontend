/* expect: expr.builtin-args */
int f(char *p, int t) { return __builtin_object_size(p, t); }
