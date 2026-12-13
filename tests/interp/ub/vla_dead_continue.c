/* expect-ub: dead-object */
/* continue ends the lifetime of the loop body's variable length array. */
int main(void) {
  int n = 2, *p = 0;
  for (int k = 0; k < 2; k++) {
    if (p) return *p;
    int a[n];
    a[0] = 1;
    p = a;
    if (k == 0) continue;
    p = 0;
  }
  return 0;
}
