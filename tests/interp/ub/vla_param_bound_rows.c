/* expect-ub: vla-size */
/* The dropped outermost bound of a two-dimensional parameter, -1. */
static int f(int n, int m, int a[n][m]) { return a[0][0]; }
int main(void) {
  int x[2][2] = {{1, 2}, {3, 4}};
  return f(-1, 2, x);
}
