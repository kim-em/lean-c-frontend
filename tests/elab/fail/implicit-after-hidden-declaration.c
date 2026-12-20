/* expect: unsupported.implicit-redeclaration -fpermissive */
/* GCC 14 makes the implicit declaration of h a declaration of the h that
   f declares, and calls it with the implicit declaration's type; not
   supported (#389 review). */
void f(void) { extern int h(int); }
int g(void) { return h(1); }
