/* expect: expr.offsetof-bitfield */
struct S { int a : 3; };
int x[__builtin_offsetof(struct S, a)];
