/* Jumps for the jump-past-initialisation warning; the backward goto and
   the jump past `d` (whose scope does not include L) must not warn. */
int f(int x) {
  goto L;
  int a = 1;
L:
  switch (x) {
    int b = 2;
  case 1:
    return b;
  }
  { int c = 3; M: return c; }
  goto M;
  int d = 4;
  goto L;
  return a + d;
}
