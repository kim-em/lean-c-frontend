/* expect-ub: dead-object */
/* A call through a pointer to a dead object. */
typedef int fn(void);
static fn *bad(void) { int x = 0; return (fn *)(void *)&x; }
int main(void) { return bad()(); }
