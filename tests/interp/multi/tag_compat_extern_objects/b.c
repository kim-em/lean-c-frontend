struct H { int (*p)[3]; unsigned e; int (*cb)(int); };
struct S { struct H h; struct S *next; };
static int arr[3] = {1, 2, 3};
static int inc(int x) { return x + 1; }
struct S s = {{&arr, 2, inc}, &s};
struct S *gp = &s;
int get(struct S *q) { return q->next == q; }
