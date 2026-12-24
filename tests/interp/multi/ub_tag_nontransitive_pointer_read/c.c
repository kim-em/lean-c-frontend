struct H { long b; double c; };
struct S { struct H *h; };
int viaA(struct S **pp);
extern void *bpv;
int main(void) { int r = viaA(bpv); struct S *q = *(struct S **)bpv; return r + (q != 0); }
