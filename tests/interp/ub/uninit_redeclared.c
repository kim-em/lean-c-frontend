/* expect-ub: indeterminate-read */
/* A backward goto reaches the declaration of x again, which makes its
   value indeterminate (C17 6.8p3, 6.7.9p10): the 7 stored on the first
   pass is gone (issue #60). */
int f(void) {
  int n = 0;
again:;
  int x;
  if (n++) return x;
  x = 7;
  goto again;
}
int main(void) { return f() == 7 ? 0 : 1; }
