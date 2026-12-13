/* expect: decl.vm-member */
void f(int n) { struct s { int a[n]; } x; (void)x; }
