/* expect-ub: no-return-value */
/* g uses the missing value of f by returning it, even though main
   discards g's (C11 6.9.1p12). */
int f(int x) { if (x) return 1; }
int g(void) { return f(0); }
int main(void) { g(); return 3; }
