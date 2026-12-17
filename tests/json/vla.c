/* Variably modified types in the JSON encoding; the checker refuses the
   corrupted encodings of tests/json/run.sh (3). */
int f(int n) {
  int a[n];
  a[0] = 1;
  int (*p)[n] = &a;
  return (*p)[0];
}
/* A [static n] parameter keeps its minimum, `staticMin` (#148). */
int g(int n, int a[static 2], int b[const static 3][n]) {
  return a[1] + b[2][0];
}
