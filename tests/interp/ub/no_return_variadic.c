/* expect-ub: no-return-value */
/* Passing the missing value, the result of a conditional, as a variadic
   argument uses it, though the callee never reads it (C11 6.9.1p12). */
int *f(int x) { if (x) return 0; }
void *v;
void sink(int n, ...) { (void)n; }
int main(void) {
  volatile int t = 1;
  sink(1, t ? f(0) : v);
  return 3;
}
