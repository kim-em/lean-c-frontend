/* expect: stmt.duplicate-case */
void f(int x) { switch (x) { case 1: case 2: case 1: ; } }
