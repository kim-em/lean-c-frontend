int stmts(int n) {
  int i, s = 0;
  for (i = 0; i < n; i++) s += i;
  for (int j = 0, k = 1; j < n; j++, k *= 2) { s += k; }
  for (;;) break;
  while (n > 0) { n--; if (n == 3) continue; }
  do s++; while (s < 10);
  if (s) s = 1; else if (n) s = 2; else s = 3;
  if (s) if (n) s = 4; else s = 5;
  switch (n) {
    case 0: s = 0; break;
    case 1: case 2: s = 1;
    case 3 ... 5: s = 2; break;
    default: { s = 9; }
  }
  switch (n) {
    while (0) { case 7: s = 7; }
    default:;
  }
  goto end;
  s = 100;
end:
  ;
  {
    int inner = s;
    { int inner2 = inner; (void)inner2; }
  }
  return s;
}
void attrs(int x) {
  switch (x) {
    case 1: x++;
      __attribute__((fallthrough));
    case 2: x++;
  }
}
