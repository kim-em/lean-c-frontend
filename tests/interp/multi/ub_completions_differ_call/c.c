struct H { long b; };
int f(struct H *h);
int use(void) { return f(0); }
