/* expect-ub: no-return-value */
/* The missing value is the result of a conditional operator, which is
   returned (C11 6.9.1p12). */
int f(int x) { if (x) return 1; }
int main(void) { int c = 1; return c ? f(0) : 2; }
