/* expect-ub: no-return-value */
/* Unary plus uses its operand (C11 6.5.3.3p2, 6.9.1p12), though the
   frontend represents it by the integer promotion alone. */
short f(int x) { if (x) return 1; }
int main(void) { +f(0); return 3; }
