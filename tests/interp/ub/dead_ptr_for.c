/* expect-ub: dead-object */
/* A pointer to a dead object as the condition of a for. */
int *f(void) { int x = 3; return &x; }
int main(void) { for (; f();) return 1; return 0; }
