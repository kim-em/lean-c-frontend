/* expect: expr.not-constant */
struct big { char c[32]; };
_Atomic struct big a;
int x = (a = a, 1);
