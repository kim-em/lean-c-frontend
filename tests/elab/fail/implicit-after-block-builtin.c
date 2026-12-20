/* expect: unsupported.implicit-redeclaration -fpermissive */
/* An implicit declaration of a built-in library function of GCC's after
   a block-scope declaration of it that is out of scope: GCC 14 gives it
   the built-in's type (#413); not supported (#398). */
void f(void) { extern int abs(int); }
int g(void) { return abs(-1); }
