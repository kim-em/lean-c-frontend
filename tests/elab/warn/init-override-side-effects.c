/* expect: init.override */
int g(void);
struct s { int a; };
void f(void) { struct s x = { .a = g(), .a = 1 }; (void)x; }
