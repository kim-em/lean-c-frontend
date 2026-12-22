struct H { int a; };
int f(struct H *h) { return h ? h->a : 2; }
