/* expect-ub: dead-object */
/* Equality comparison of a pointer to a dead object with a null pointer. */
int *f(void) { int x = 3; return &x; }
int main(void) { return f() == 0; }
