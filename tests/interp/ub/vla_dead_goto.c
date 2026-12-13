/* expect-ub: dead-object */
/* goto out of the block ends the lifetime of its variable length array. */
int main(void) {
  int n = 2, *p = 0;
  {
    int a[n];
    a[0] = 1;
    p = a;
    goto out;
  }
out:
  return *p;
}
