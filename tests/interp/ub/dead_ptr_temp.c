/* expect-ub: dead-object */
/* A pointer into a temporary, after the end of its full expression. */
struct S { int a[2]; };
static struct S mk(void) { struct S s = { { 1, 2 } }; return s; }
int main(void) { int *q = mk().a; return q != 0; }
