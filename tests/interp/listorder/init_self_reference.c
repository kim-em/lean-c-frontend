/* expect-exit: 9 */
/* Initialiser values that write another subobject of the object they
   initialise (issue #166, Codex's review of PR #174; issue #233): each
   value is evaluated at its own step, in step order (decision 56), which
   is initialiser-list order (C17 6.7.9p19). So `[1] = 1` is stored
   first and the later value `(a[1] = 9, 2)` then writes 9 into it, and
   likewise for `p.y` and `b[1]` (so the loop's body never runs). GCC
   initialises in layout order and gives 1, so this program is not
   compared with GCC: the interpreter must give exit 9, and so must the
   --emit=c output compiled by GCC, whose assignments follow the steps. */
struct P { int x, y; };
int main(void) {
  int a[2] = { [1] = 1, [0] = (a[1] = 9, 2) };
  struct P p = { .y = 3, .x = (p.y = 8, 4) };
  int r = 0;
  for (int b[2] = { [1] = 1, [0] = (b[1] = 7, 2) }; b[1] == 1; b[1] = 0) r = b[0];
  return a[1] * (a[0] == 2 && p.x == 4 && p.y == 8 && r == 0);
}
