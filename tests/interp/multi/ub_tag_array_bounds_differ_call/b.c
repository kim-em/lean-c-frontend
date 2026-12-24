struct H { int (*p)[4]; };
struct S { struct H *h; };
int get(struct S *s);
int main(void) { return get(0); }
