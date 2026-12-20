/* An implicit declaration of a function whose block-scope declaration is
   out of scope (#398): a declaration of that function (its declLocs), with
   the type `int ()` where it is visible, so the calls have no prototype
   (tests/json/run.sh encodes this directory with -fpermissive). */
void f(void) { extern int h(char *); }
int g(void) { return h(1) + h(1, 2); }
void a(void) { extern int (*fp)(int); }
int k(void) { return fp(3); }
/* Declared again by a call written alone after the implicit declaration's
   block has ended, without a warning; then visible in that block. */
int m(void) { { h(1); } h(2); return (&h)(3) + (h)(4); }
