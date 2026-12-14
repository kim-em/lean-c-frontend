/* expect: profile.switch at 4:14 */
int f(int x, int y) {
  switch (x)
    if (y) { case 1: return 1; }
  return 0;
}
