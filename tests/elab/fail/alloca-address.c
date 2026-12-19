/* expect: expr.undeclared */
/* __builtin_alloca names no function (#365). */
void *(*f)(unsigned long) = __builtin_alloca;
