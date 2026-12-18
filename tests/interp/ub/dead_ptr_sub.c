/* expect-ub: dead-object */
/* Subtraction of a pointer to a dead object from a live one. */
int *f(void) { int x = 3; return &x; }
int main(void) { int y[2]; return (int)(y - f()); }
