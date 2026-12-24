struct H { int a; };
struct S { struct H *h; };
int use(struct S *s);
int ptr(struct S **pp);
static struct H bh = {1};
static struct S bs = {&bh};
struct S *bp = &bs;
int fromb(void) { struct H h = {1}; struct S s = {&h}; return use(&s) + s.h->a + ptr(&bp); }
