/* expect-ub: no-return-value */
/* The value of a double function that fell off its end is used in a
   floating comparison (C11 6.9.1p12). */
double f(void) {}
int main(void) { return f() > 0.0; }
