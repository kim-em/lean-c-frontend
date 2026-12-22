/* expect-ub: dead-object */
/* goto * through a pointer to a dead object. */
static void *bad(void) { int x = 0; return &x; }
int main(void) { goto *bad(); return 0; }
