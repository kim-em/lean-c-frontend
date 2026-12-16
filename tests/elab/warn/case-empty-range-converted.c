/* expect: stmt.empty-range */
/* gcc: empty range specified */
void f(unsigned x) { switch (x) { case 1 ... 4294967296UL: break; } }
