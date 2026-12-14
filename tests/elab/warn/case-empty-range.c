/* expect: stmt.empty-range */
void f(int x) { switch (x) { case 2 ... 1: break; } }
