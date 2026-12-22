/* expect-ub: dead-object */
/* Passing a pointer to a dead object, to a function that ignores it. */
int *f(void) { int x = 3; return &x; }
static int g(int *p) { (void)p; return 0; }
int main(void) { return g(f()); }
