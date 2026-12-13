/* expect: decl.typedef-redefinition */
/* C11 6.7p3: a typedef name of variably modified type is not redefined. */
void f(int n) {
  typedef int A[n];
  typedef A A;
}
