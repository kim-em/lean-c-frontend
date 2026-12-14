/* expect: profile.switch at 5:22 */
int f(int x) {
  int r = 0;
  switch (x) {
  case 0: for (;;) { default: r++; break; }
  }
  return r;
}
