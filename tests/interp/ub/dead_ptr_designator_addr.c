/* expect-ub: dead-object */
/* Forming &bad()->m through a pointer to a dead structure uses it. */
struct S { int a, m; };
static struct S *bad(void) { struct S s = { 1, 2 }; return &s; }
int main(void) { (void)&bad()->m; return 0; }
