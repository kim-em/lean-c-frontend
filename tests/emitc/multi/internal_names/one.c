/* Every unit has objects and functions of internal linkage with the same
   names, string literals, and block-scope statics and compound literals
   that --emit=c lifts under generated names: each unit's are its own. */
static int state = 1;
static int helper(int x) { return x + state; }
static const char *tag(void) { return "one"; }
int one(int x) {
  static int calls;
  int *p = (int[]){ x, 2 * x };
  calls++;
  state += p[1];
  return helper(x) * 100 + calls;
}
const char *one_tag(void) { return tag(); }
