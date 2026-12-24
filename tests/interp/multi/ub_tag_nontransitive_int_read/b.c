struct H { int a; };
struct S { struct H *h; };
int useb(struct S *s) { return s == 0; }
