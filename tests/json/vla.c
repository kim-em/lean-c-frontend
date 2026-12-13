/* Variably modified types in the JSON encoding; the checker refuses the
   corrupted encodings of tests/json/run.sh (3). */
int f(int n) {
  int a[n];
  a[0] = 1;
  int (*p)[n] = &a;
  return (*p)[0];
}
