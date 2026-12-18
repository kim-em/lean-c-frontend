/* expect-ub: dead-object */
/* A block-scope object whose block has been left: reading p is undefined. */
int main(void) {
  int *p;
  { int x = 1; p = &x; }
  if (p) return 1;
  return 0;
}
