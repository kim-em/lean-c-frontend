struct H { int (*p)[4]; };
struct S { struct H *h; int x; };
int get(struct S *s);
int arr[4] = {1, 2, 3, 4};
int main(void) { struct H h = {&arr}; struct S s = {&h, 5}; return get(&s); }
