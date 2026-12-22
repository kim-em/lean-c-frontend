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
/* A goto in a statement expression before one that leaves variable length
   arrays: the warning is at the latter. */
void g(int n) {
  (void)({ if (n) goto S; S: 0; });
  { int a[n]; a[0] = 0; if (n) goto L; }
  int x = 1;
L: (void)x;
}
