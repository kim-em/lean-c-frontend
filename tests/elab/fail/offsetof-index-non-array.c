/* expect: expr.offsetof */
struct s { int x; };
unsigned long o = __builtin_offsetof(struct s, x[1]);
