/* expect-ub: no-return-value */
/* The desired value of a compare-exchange is used even when the
   comparison fails and it is not stored (C11 6.9.1p12). */
int *f(int x) { if (x) return 0; }
int main(void) {
  volatile int t = 1;
  int o = 0, e = 1;
  void *slot = &o, *ex = &e, *v = 0;
  __atomic_compare_exchange_n(&slot, &ex, t ? f(0) : v, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  return 3;
}
