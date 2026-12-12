/* expect: stmt.duplicate-case */
void f(int x) { switch (x) { case 1 ... 5: case 3: ; } }
