static int state = 1000;
static int helper(int x) { return x - state; }
static const char *tag(void) { return "two"; }
int two(int x) {
  static int calls;
  int *p = (int[]){ x, 3 * x };
  calls += 2;
  state -= p[1];
  return helper(x) * 100 - calls;
}
const char *two_tag(void) { return tag(); }
