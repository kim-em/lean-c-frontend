/* expect-exit: 1 */
/* Initialisation in initialiser-list order (C17 6.7.9p19, issue #166):
   a[1] is initialised first, and its value writes 9 into a[0]; a[0]'s own
   initialisation, later in the list, gives it 1. GCC initialises in layout
   order (a[0] first) and gives 9, so this program is not compared with
   GCC: the interpreter must give exit 1, and so must the --emit=c output
   compiled by GCC, whose assignments follow the steps. */
int main(void) {
  int a[2] = { [1] = (a[0] = 9, 2), [0] = 1 };
  struct { int x, y; } p = { .y = (p.x = 7, 2), .x = 1 };
  return a[0] * p.x * (a[1] == 2 && p.y == 2);
}
