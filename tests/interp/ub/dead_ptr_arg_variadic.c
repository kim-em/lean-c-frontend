/* expect-ub: dead-object */
/* Passing a pointer to a dead object as a variadic argument never read. */
int *f(void) { int x = 3; return &x; }
static int g(int n, ...) { return n; }
int main(void) { return g(0, f()); }
