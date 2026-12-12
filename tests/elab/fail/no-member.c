/* expect: expr.member */
struct S { int a; };
int x[__builtin_offsetof(struct S, b)];
