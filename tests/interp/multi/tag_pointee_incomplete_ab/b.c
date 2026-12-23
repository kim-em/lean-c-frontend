struct H { int a; };
struct S { int x; struct H *h; };
static struct H hh = {1};
struct S s = {7, &hh};
int geth(void) { return s.h->a; }
