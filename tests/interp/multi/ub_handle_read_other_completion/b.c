struct H { int a; int b; };
static struct H hb = { 4, 0 };
struct H *mkb(void) { return &hb; }
