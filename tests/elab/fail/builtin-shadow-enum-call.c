/* expect: expr.call */
/* An enumeration constant hides the builtin of its name (#477), and is
   not a function (GCC 14: "called object is not a function"). */
enum { __builtin_trap = 5 };
void f(void) { __builtin_trap(); }
