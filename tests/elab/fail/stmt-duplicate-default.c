/* expect: stmt.duplicate-default */
void f(int x) { switch (x) { default: default: ; } }
