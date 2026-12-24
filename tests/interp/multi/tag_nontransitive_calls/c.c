struct H { long b; double c; };
struct S { struct H *h; };
int use(struct S *s);
int fromb(void);
int main(void) { struct H h = {2, 3.0}; struct S s = {&h}; return use(&s) + fromb() + (int)s.h->b + (int)s.h->c; }
