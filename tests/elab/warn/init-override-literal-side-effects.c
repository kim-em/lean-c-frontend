/* expect: init.override */
/* gcc: initialized field with side-effects overwritten */
int g(void);
void f(void) { int a[4] = { [1] = ((int[2]){ g(), 1 })[1], [1] = 2 }; (void)a; }
