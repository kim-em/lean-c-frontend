/* Old-style definitions with a prototype visible: `--emit=c` declares them
   with the prototype, not the promoted types, so that the calls convert
   their arguments to the prototype's types again (enum E, not unsigned
   int); `_Atomic enum E` is not promoted, as in GCC. */
#include <stdio.h>
enum E { E1 = 42 };
int f(enum E);
int f(x) enum E x; { return x; }
int g(_Atomic enum E);
int g(x) _Atomic enum E x; { return x + 1; }
int main(void) {
  printf("%d %d\n", f(E1), g(E1));
  return 0;
}
