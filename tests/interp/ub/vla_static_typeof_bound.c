/* expect-ub: static-array */
/* A `[static 2]` parameter whose element type has a bound set by a type
   name inside a `typeof` (`vlaBoundExpr`): the check runs once it is set. */
void f(int n, void *p, __typeof__(*(int (*)[n])p) a[static 2]) { (void)a; }
int main(void) {
  int x[1][3];
  f(3, x, x);
  return 0;
}
