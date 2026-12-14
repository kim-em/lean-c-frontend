static int a[4][4];
static int f(int n, int m) {
  static int (*p)[n][m];
  static int (*q)[n] = (int (*)[n])a;
  if (!p) p = (int (*)[n][m])a;
  (*p)[0][1] += 2;
  return (int)sizeof **p + (int)sizeof *q + (*p)[0][1];
}
int other(int n, int m) {
  int x = f(n, m);
  return x * 100 + f(m, n);
}
