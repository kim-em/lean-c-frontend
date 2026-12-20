/* expect: expr.undeclared */
/* An attribute's argument is typed as an expression (#379 review). */
void *f(int) __attribute__((alloc_size(n)));
