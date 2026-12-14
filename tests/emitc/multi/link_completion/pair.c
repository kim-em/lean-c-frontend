struct S { int a, b; };
struct T { long x; char c; };
static struct S s = { 3, 4 };
static struct T t = { 30, 5 };
struct S *mk(void) { return &s; }
int get(struct S *p) { return p->a + p->b + (int)t.x + t.c; }
