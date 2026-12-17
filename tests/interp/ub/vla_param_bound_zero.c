/* expect-ub: vla-size */
/* A definition's parameter declared int a[n] evaluates n on entry, and it
   must be positive (C11 6.7.6.2p5; the parameters of a definition have
   block scope, 6.2.1p4, so n is not treated as *), even when n has no side
   effects and the adjustment drops the bound (decision 37). */
static void f(int n, int a[n]) { (void)a; }
int main(void) {
  int x = 1;
  f(0, &x);
  return 0;
}
