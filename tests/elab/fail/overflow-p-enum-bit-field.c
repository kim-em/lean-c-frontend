/* expect: expr.builtin-args */
/* A bit-field as wide as its enumerated type has that type (a narrower one
   has an integer type of its width, which is accepted). */
enum E { A };
struct S { enum E b : 32; enum E n : 2; } s;
int f(void) { return __builtin_add_overflow_p(1, 2, s.n) + __builtin_add_overflow_p(1, 2, s.b); }
