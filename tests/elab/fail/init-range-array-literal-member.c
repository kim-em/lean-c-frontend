/* expect: init.range-array at 6:35 */
/* Also after a member designator, the literal in parentheses and after
   `__extension__` (#349). */
struct Q { int *p; int k; };
void f(void) {
  struct Q a[2] = { [0 ... 1].p = (__extension__ ((int[2]){1, 2})) };
  (void)a;
}
