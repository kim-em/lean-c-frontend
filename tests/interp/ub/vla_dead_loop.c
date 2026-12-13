/* expect-ub: dead-object */
/* The array of the previous iteration is dead before the next one is
   allocated. */
int main(void) {
  int *p = 0;
  for (int k = 1; k < 3; k++) {
    if (p) return *p;
    int a[k];
    a[0] = k;
    p = a;
  }
  return 0;
}
