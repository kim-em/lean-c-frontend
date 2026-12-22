/* Floating-point operations whose values are discarded, in the parameter
   declarators of two definitions, with file-scope asm, which keeps the
   definitions in source order, here not that of their prototypes: each
   operation's object is declared with the definition that uses it. When
   the objects were shared by type, the second definition used the object
   before its declaration, which GCC rejected (Codex review of #227). */
#pragma STDC FENV_ACCESS ON
#include <stdio.h>
__asm__("");
int k2(double d, int a[((void)(2.0 / d), 1)]);
int k1(double d, int a[((void)(1.0 / d), 1)]) { return a != 0; }
int k2(double d, int a[((void)(2.0 / d), 1)]) { return a != 0; }
int main(void) {
  int x[4];
  printf("%d %d\n", k1(2.0, x), k2(2.0, x));
  return 0;
}
