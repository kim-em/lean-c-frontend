/* expect: expr.builtin-args */
/* __builtin_copysign takes two arguments (#230). */
double f(double x) { return __builtin_copysign(x); }
