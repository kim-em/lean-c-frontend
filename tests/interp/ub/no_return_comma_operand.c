/* expect-ub: no-return-value */
/* The missing value is the right operand of a comma, whose value is
   returned (C11 6.9.1p12). */
int f(int x) { if (x) return 1; }
int main(void) { int a = 0; return (a, f(0)); }
