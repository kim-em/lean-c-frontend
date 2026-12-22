/* expect: expr.type count 1 */
/* The argument of `assume` must be a scalar, as a controlling expression
   must (GCC 14: "used struct type value where scalar is required"; #520). */
struct S { int a; };
int f(struct S s) { __attribute__((assume(s))); return s.a; }
