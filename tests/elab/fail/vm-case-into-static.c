/* expect: stmt.jump-into-vm-scope */
/* A switch that jumps into the scope of a block-scope static pointer to a
   two-dimensional variable length array: C11 6.8.4.2p2. */
int f(int n, int m) {
  switch (n) {
    static int (*p)[n][m];
  case 1:
    return p != 0;
  }
  return 0;
}
