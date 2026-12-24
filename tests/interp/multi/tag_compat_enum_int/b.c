struct H { unsigned int e; };
struct S { struct H *h; };
int get(struct S *s);
int main(void) { struct H h = {2}; struct S s = {&h}; return get(&s) + 4; }
