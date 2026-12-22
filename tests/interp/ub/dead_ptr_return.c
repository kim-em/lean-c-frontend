/* expect-ub: dead-object */
/* Returning a pointer to a dead object (f's), whatever the caller does. */
int *f(void) { int x = 3; return &x; }
static int *h(void) { return f(); }
int main(void) { h(); return 0; }
