/* expect-ub: dead-object */
/* Arithmetic on a pointer to a dead object, even + 0. */
int *f(void) { int x = 3; return &x; }
int main(void) { int *q; q = f() + 0; return 0; }
