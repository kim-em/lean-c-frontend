/* expect: decl.implicit-function -fpermissive */
/* gcc: implicit declaration of function 'h' */
/* GCC 14 makes the implicit declaration of h a declaration of the h that
   f declares, with the implicit declaration's type, `int h()`, where it is
   visible (#389, #398): the calls have no prototype. */
void f(void) { extern int h(char *); }
int g(void) { return h(1) + h(1, 2); }
int k(void) { return h(1.0); }
int h(char *);
int m(void) { return h("x"); }
_Static_assert(sizeof(h(0)) == sizeof(int), "the implicit declaration's type");
