int twice(int x) {
  int r;
  __asm__("leal (%1,%1), %0" : "=r"(r) : "r"(x));
  return r;
}
