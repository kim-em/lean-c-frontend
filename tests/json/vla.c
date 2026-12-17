/* Variably modified types in the JSON encoding; the checker refuses the
   corrupted encodings of tests/json/run.sh (3). */
int f(int n) {
  int a[n];
  a[0] = 1;
  int (*p)[n] = &a;
  return (*p)[0];
}
/* An array parameter keeps its outermost bound, `outerBound` (#148,
   decision 37): a constant one, or the bound the entry sets. */
int g(int n, int a[static 2], int b[const static 3][n], int c[n]) {
  return a[1] + b[2][0] + c[0];
}
