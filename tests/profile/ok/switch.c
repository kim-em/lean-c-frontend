/* Structured switch statements, which --reject=switch accepts: every
   case and default label is directly in the top-level statement list of
   its switch body, possibly after other labels. */
int f(int x, int y) {
  int r = 0;
  switch (x) {
  case 0:
  case 1: r = 1; break;
  L: case 2: default: r = 2;
    switch (y) { case 7: r = 7; break; }
    for (int i = 0; i < y; i++) r++;
    break;
  case 3 ... 5: { r = 3; if (y) break; }
  }
  switch (x) case 9: r = 9;
  if (r > 100) goto L;
  return r;
}
