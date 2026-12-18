/* expect-ub: dead-object */
/* A pointer to a dead object as the condition of ?:. */
int *f(void) { int x = 3; return &x; }
int main(void) { return f() ? 1 : 2; }
