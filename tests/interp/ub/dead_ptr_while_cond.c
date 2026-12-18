/* expect-ub: dead-object */
/* A pointer to a dead object as the whole condition of a while. */
int *f(void) { int x = 3; return &x; }
int main(void) { while (f()) return 1; return 0; }
