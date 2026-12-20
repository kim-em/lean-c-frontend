/* expect: attr.bad-argument -std=c23 */
/* [[fallthrough]] takes no arguments (#376). */
int f(int x) {
  switch (x) {
  case 1: x++; [[fallthrough(1)]];
  case 2: break;
  }
  return x;
}
