struct H { int a; };
static _Atomic struct H hb = { 4 };
_Atomic struct H *mkb(void) { return &hb; }
int readb(_Atomic struct H *h) { struct H v = *h; return v.a; }
