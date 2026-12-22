/* expect-ub: dead-object */
/* A pointer to a dead object as the condition of an if. */
int *f(void) { int x = 3; return &x; }
int main(void) { if (f()) return 1; return 0; }
