/* expect: stmt.jump-into-vm-scope */
void f(int n) {
  goto l;
  int (*p)[n];
l:
  (void)p;
}
