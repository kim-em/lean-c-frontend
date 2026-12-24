struct H { int a; };
struct S { struct H *h; };
static struct H bh = {1};
static struct S bs = {&bh};
struct S *bp = &bs;
void *bpv = &bp;
