struct H { int (*cb)(int); };
struct S { struct H *h; };
int get(struct S *s);
static int twice(int x) { return 2 * x; }
int main(void) { struct H h = {twice}; struct S s = {&h}; return get(&s); }
