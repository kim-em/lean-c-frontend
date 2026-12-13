/* expect: stmt.jump-into-vm-scope */
void f(int n) {
  typedef int A[n];
  goto l;
  A *p;
l:
  p = 0;
  (void)p;
}
