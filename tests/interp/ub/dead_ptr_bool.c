/* expect-ub: dead-object */
/* Conversion of a pointer to a dead object to _Bool. */
int *f(void) { int x = 3; return &x; }
int main(void) { _Bool b = f(); return b; }
