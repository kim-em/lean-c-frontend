/* Jumps past an initialisation from the scope of variable length arrays,
   which free them: each `goto` is checked at its own position. */
void f(int n) {
  { int a[n]; a[0] = 0; if (n) goto L; }
  { if (n) goto M; }
  int x = 1;
L: (void)x;
  int y = 1;
M: (void)y;
}
