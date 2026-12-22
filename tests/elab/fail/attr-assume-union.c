/* expect: expr.type count 1 */
/* GCC 14: "used union type value where scalar is required" (#520). */
union U { int a; };
int f(union U u) { __attribute__((assume(u))); return u.a; }
