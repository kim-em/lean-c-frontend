/* expect: decl.conflicting-types -fpermissive gcc=-fpermissive */
/* A parameter type that the default argument promotions change is not
   compatible with `int h()` (C11 6.7.6.3p15; GCC 14, #398). */
void f(void) { extern int h(char); }
int g(void) { return h(1); }
