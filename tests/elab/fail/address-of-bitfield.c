/* expect: expr.addr-bitfield */
struct s { int b : 3; } v;
int *p = &v.b;
