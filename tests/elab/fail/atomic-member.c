/* expect: unsupported.atomic-member */
struct P { int a, b; };
_Atomic struct P p;
int f(void) { return p.a; }
