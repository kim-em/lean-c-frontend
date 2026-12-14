/* expect: expr.sizeof-bitfield */
struct s { int b : 3; } v;
unsigned long n = sizeof v.b;
