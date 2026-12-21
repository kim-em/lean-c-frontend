struct H { long b; };
int g(struct H *h) { return h ? (int)h->b : 3; }
