/* expect: expr.alignof-bitfield */
struct s { int b : 3; } v;
int a = __alignof__(v.b);
