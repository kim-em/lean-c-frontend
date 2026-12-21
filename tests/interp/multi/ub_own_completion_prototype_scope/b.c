struct H { long b; };
int foreign(struct H *h) { return h ? (int)h->b : 2; }
