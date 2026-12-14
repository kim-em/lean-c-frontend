/* expect: stmt.empty-range */
/* gcc: empty range specified */
void f(int x) { switch (x) { case 2 ... 1: break; } }
