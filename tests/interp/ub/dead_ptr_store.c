/* expect-ub: dead-object */
/* Storing a pointer to a dead object by assignment. */
int *f(void) { int x = 3; return &x; }
int *g;
int main(void) { g = f(); return 0; }
