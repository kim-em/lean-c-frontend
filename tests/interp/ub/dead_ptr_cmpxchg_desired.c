/* expect-ub: dead-object */
/* The desired value of a failing compare-exchange is used too. */
static int *dangle(void) { int x = 3; return &x; }
int main(void) {
  int y, z, *p = &y, *e = &z;
  return __atomic_compare_exchange_n(&p, &e, dangle(), 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
}
