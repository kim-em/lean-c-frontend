/* expect: stmt.duplicate-case */
/* A wide range over a few earlier values. */
void f(int x) { switch (x) { case 100000: case 0 ... 1000000: ; } }
