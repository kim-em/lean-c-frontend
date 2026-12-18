/* expect-ub: dead-object */
/* Issue #292: the value f returns points to its x, whose lifetime ended. */
int *f(void) { int x = 3; return &x; }
int main(void) { int *p = f(); if (p) return 1; return 0; }
