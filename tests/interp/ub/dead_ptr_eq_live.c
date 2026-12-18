/* expect-ub: dead-object */
/* Equality comparison of a pointer to a dead object with a live one. */
int *f(void) { int x = 3; return &x; }
int main(void) { int y = 0; return &y != f(); }
