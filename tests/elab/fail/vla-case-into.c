/* expect: stmt.jump-into-vm-scope */
void f(int n) {
  switch (n) {
  case 0:;
    int a[n];
  case 1:
    a[0] = 1;
  }
}
