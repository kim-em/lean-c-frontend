/* GNU labels as values in an inline definition whose symbol a second
   name, declared with __asm__, defines externally: the label belongs to
   the inline body, and the external definition is the one called. */
#include <stdio.h>

inline int f(void) { static void *const p = &&L; goto *p; L: return 1; }
int g(void) __asm__("f");
int g(void) { return 2; }

int main(void) { printf("%d\n", g()); return 0; }
