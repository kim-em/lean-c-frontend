int total(int n) {
  int v[n];
  v[0] = n;
  v[n - 1] = 6;
  return v[0] + v[n - 1] + (int)sizeof v;
}
