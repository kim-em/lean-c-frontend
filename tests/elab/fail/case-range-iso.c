/* expect: stmt.case-range -std=c17 */
void f(int x) { switch (x) { case 1 ... 2: ; } }
