/* expect-ub: dead-object */
/* The arm of a ?: whose result is used (stored): a pointer to a dead object. */
void *f(void) { int x = 3; return &x; }
int main(void) { int c = 1; const void *r = c ? f() : (const void *)0; return r != 0; }
