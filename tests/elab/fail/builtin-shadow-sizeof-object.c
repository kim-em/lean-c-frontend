/* expect: expr.call */
/* Also in the operand of sizeof (#477). */
int f(void) { int __builtin_constant_p = 0; return sizeof(__builtin_constant_p(1)); }
