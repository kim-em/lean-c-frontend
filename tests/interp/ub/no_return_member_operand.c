/* expect-ub: no-return-value */
/* The missing structure value is the operand of a member access
   (C11 6.9.1p12). */
struct S { int a; };
struct S f(int x) { if (x) { struct S s = { 1 }; return s; } }
int main(void) { return f(0).a; }
