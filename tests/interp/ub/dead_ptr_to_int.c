/* expect-ub: dead-object */
/* Conversion of a pointer to a dead object to an integer. */
int *f(void) { int x = 3; return &x; }
int main(void) { return (int)((unsigned long)f() & 1); }
