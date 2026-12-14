/* expect: profile.switch at 7:5 */
int f(int x) {
  int r = 0;
  switch (x) {
  case 0: r = 1; break;
  {
    case 1: r = 2;
  }
  }
  return r;
}
