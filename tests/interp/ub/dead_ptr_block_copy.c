/* expect-ub: dead-object */
/* Copying a pointer to a dead object reads it (a non-character lvalue). */
int main(void) {
  int *p, *q;
  { int x = 1; p = &x; }
  q = p;
  (void)q;
  return 0;
}
