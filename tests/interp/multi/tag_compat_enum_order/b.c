enum E { Y = 1, X = 0 };
struct H { int a; };
struct S { enum E e; struct H *h; };
int get(struct S *s);
int main(void) { struct S s = {Y, 0}; return get(&s) + 1; }
