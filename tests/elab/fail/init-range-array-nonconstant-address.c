/* expect: init.array at 6:35 */
/* The address of an automatic object is not constant there, nor a member
   reached through a range and a member designator (#349). */
struct M { int *m[2]; };
void f(int x) {
  struct M a[2] = { [0 ... 1].m = { 0, &x } };
  (void)a;
}
