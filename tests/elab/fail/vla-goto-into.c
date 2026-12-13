/* expect: stmt.jump-into-vm-scope */
void f(int n) {
  goto l;
  {
    int a[n];
  l:
    a[0] = 1;
  }
}
