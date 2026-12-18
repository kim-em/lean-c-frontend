/* expect-ub: dead-object */
/* The array member of a dead structure, decayed: a use of the pointer. */
struct S { int a[2]; };
static struct S *bad(void) { struct S s = { { 1, 2 } }; return &s; }
int main(void) { (void)bad()->a; return 0; }
