/* expect: expr.sizeof-incomplete */
struct T;
int a[sizeof(struct T)];
