/* expect: decl.implicit-function -fpermissive */
/* gcc: implicit declaration of function 'h' */
/* GCC 14 makes the implicit declaration of h a declaration of the h that
   f declares, with the implicit declaration's type, `int h()`, where it is
   visible (#389, #398): the calls have no prototype (with the block's,
   h(1), h(1, 2) and h(1.0) would be errors). The implicit declaration is
   in g's body only, but the call in k, of h written alone, declares h
   again, without a warning, as in GCC 14 (one warning in all); after the
   prototype at file scope, the calls have it. */
void f(void) { extern int h(char *); }
int g(void) { return h(1) + h(1, 2); }
int k(void) { return h(1.0); }
int h(char *);
int m(void) { return h("x"); }
