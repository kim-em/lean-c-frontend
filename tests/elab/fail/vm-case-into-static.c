/* expect: stmt.jump-into-vm-scope */
/* A switch that jumps into the scope of a block-scope static pointer to a
   two-dimensional variable length array: C11 6.8.4.2p2. The array type is
   a typedef outside the switch, so the jump crosses only the static's
   declaration (its `vmStatic` statement), and no bounds of its own. */
int f(int n, int m) {
  typedef int A[n][m];
  switch (n) {
    static A *p;
  case 1:
    return p != 0;
  }
  return 0;
}
