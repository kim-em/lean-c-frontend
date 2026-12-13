/* expect-ub: no-return-value */
/* The missing value of a double function is used in arithmetic. */
double f(void) {}
int main(void) { double d = -f() * 2.0; return d > 0; }
