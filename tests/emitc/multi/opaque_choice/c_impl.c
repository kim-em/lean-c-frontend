struct H { int v; };
static struct H one = { 11 };
struct H *make(void) { return &one; }
int val(struct H *h) { return h->v; }
void bump(struct H *h, int k) { h->v += k; }
