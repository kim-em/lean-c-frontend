/* expect: expr.typeof-bitfield */
/* typeof of a bit-field in parentheses is an error; through a statement
   expression it is the field's value (#392, as in GCC). */
struct B { int f : 3; } b;
__typeof__((b.f)) t;
