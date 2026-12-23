struct H { int a; };
struct S { int x; struct H *h; };
static struct H hh = {5};
static struct S v = {7, &hh};
void *getp(void) { return &v; }
