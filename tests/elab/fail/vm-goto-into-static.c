/* expect: stmt.jump-into-vm-scope */
/* A jump into the scope of a block-scope static pointer to a variable
   length array whose declaration sets no bounds of its own (the typedef
   set them): C11 6.8.6.1p1. */
int f(int n) {
  typedef int Row[n];
  goto L;
  static Row *p;
L:
  return p != 0;
}
