/* expect: stmt.duplicate-case */
/* A value before a range that covers it (the range is checked against the
   single values). */
void f(int x) { switch (x) { case 1: case 7: case 2 ... 9: ; } }
