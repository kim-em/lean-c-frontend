/* expect: expr.type count 1 */
/* A function designator as `assume`'s argument, which is not converted
   to a pointer either: GCC 14 crashes on it (an internal compiler error),
   so it is rejected (#520). */
int f(int x) { __attribute__((assume(f))); return x; }
