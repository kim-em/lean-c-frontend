/* expect: init.override */
/* gcc: initialized field with side-effects overwritten */
int g(void);
struct s { int a; };
void f(void) { struct s x = { .a = g(), .a = 1 }; (void)x; }
