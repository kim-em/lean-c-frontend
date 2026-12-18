/* expect-ub: dead-object */
/* A pointer to a variable length array whose scope ended, tested. */
int main(void) {
  int n = 3, *p = 0;
  { int a[n]; a[0] = 1; p = a; }
  return p != 0;
}
