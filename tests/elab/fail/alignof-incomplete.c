/* expect: expr.alignof-incomplete */
struct s;
int a = _Alignof(struct s);
