struct H { long b; };
struct H *mkb(void);
int use(void) { return mkb() != 0; }
