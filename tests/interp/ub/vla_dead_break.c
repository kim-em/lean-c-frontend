/* expect-ub: dead-object */
/* break ends the lifetime of the loop body's variable length array. */
int main(void) {
  int n = 2, *p = 0;
  for (;;) {
    int a[n];
    a[0] = 1;
    p = a;
    break;
  }
  return *p;
}
