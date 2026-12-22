/* expect-ub: dead-object */
/* A pointer to a dead object as the condition of a while. */
int *f(void) { int x = 3; return &x; }
int main(void) { int n = 0; while (f() && n < 1) n++; return n; }
