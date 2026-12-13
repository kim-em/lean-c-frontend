/* expect: stmt.jump-into-vm-scope */
void f(int n) {
  typedef int A[n];
  switch (n) {
  case 0:;
    A *p;
  case 1:
    p = 0;
    (void)p;
  }
}
