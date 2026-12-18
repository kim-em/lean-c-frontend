/* expect-ub: dead-object */
/* A pointer to a dead object as the condition of a do. */
int *f(void) { int x = 3; return &x; }
int main(void) { int n = 0; do n++; while (f()); return n; }
