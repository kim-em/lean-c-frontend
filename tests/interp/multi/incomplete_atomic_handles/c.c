struct H { long b; };
static _Atomic struct H hc = { 7 };
_Atomic struct H *mkc(void) { return &hc; }
int readc(_Atomic struct H *h) { struct H v = *h; return (int)v.b; }
