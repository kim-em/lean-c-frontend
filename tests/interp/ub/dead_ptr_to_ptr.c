/* expect-ub: dead-object */
/* Conversion of a pointer to a dead object to another pointer type. */
int *f(void) { int x = 3; return &x; }
int main(void) { char *c = (char *)f(); return c != 0; }
