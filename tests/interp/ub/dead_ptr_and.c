/* expect-ub: dead-object */
/* A pointer to a dead object as the second operand of &&. */
int *f(void) { int x = 3; return &x; }
int main(void) { int one = 1; return one && f(); }
