/* GCC 14's `assume` attribute (#520): its argument is typed and not
   evaluated, as a scalar; side effects, calls, pointers and floating
   values are accepted, and lowering drops it. Neither `g`, named only in
   it, is used, nor does `y` have its address taken. */
extern int g;
int h(int);
int f(int x, int *p, double d) {
  int y = 1;
  __attribute__((assume(x > 0)));
  __attribute__((assume(x++ > 0), assume(h(x) != 0)));
  __attribute__((assume(p), assume(*p == g), assume(d)));
  __attribute__((assume(&y != 0)));
  __attribute__((unused, assume((x = 3))));
  __attribute__((__assume__(sizeof(struct { int a; }) == 4)));
  __attribute__((assume(x ? 1 : 0)));
  return x + y;
}
